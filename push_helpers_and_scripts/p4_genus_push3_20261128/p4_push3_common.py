#!/usr/bin/env python3
"""Shared hardened branch certification (strict Codex F22 + Nakayama layer check) and
exact truncated-branch DVR arithmetic helpers for Paper 4 Exact Genus Push-2.

All computations run single-threaded (flint.ctx.threads = 1) over F_p, p = 1,000,003.
"""
import math
import sys
from math import comb
from pathlib import Path
import numpy as np
from flint import fq_default_ctx, fq_default_poly_ctx, nmod_mat

sys.dont_write_bytecode = True
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
if str(T5_LIB) not in sys.path:
    sys.path.insert(0, str(T5_LIB))

import flint
flint.ctx.threads = 1

from p4_common import P
from p4_branches import extract_branches
from p4_puiseux import taylor_y
from p4_gens import TRIP
from p4_lemmas import taylor


class NeedMore(Exception):
    pass


def order(f):
    return next((i for i, x in enumerate(f.coeffs()) if not x.is_zero()), None)


def branch_eval(rows, br, n):
    F = br["F"]
    rx = F.RX
    u, y, e = br["u_s"], br["y_s"], br["q_tot"]
    assert u == rx([u[e]]).left_shift(e), "Unexpected non-monomial u_s on branch"
    ec = u[e]
    cp = [F.K(1)]
    for _ in range((n - 1) // e + 1):
        cp.append(cp[-1] * ec)
    oy = order(y)
    if oy is None:
        top = 0
    elif oy == 0:
        top = len(rows) - 1
    else:
        top = (n - 1) // oy
    value = rx([])
    for row in reversed(rows[: top + 1]):
        value = value.mul_low(y, n)
        cs = row.coeffs()[: len(cp)]
        vs = [F.K(0)] * (1 + (len(cs) - 1) * e) if cs else []
        for j, x in enumerate(cs):
            if not x.is_zero():
                vs[j * e] = br["emb"](x) * cp[j]
        value += rx(vs)
    return value.truncate(n)


def local_rows(data, c, n):
    E, NT, NS, D = data

    def convert(rs):
        return [c["emb_p"](v.truncate(n)) for v in rs]

    if c["kind"] == "binf":
        return (
            convert(E[::-1][: n + 1]),
            convert([-v for v in NT[::-1][:n]]),
            convert([-v for v in NS[::-1][:n]]),
            c["emb_p"](D),
        )
    return (*(taylor_y(convert(a), c["beta"], n + 1) for a in (E, NT, NS)), c["emb_p"](D))


def exact_quot(a, d, k):
    """Exact power-series quotient a / d mod s^{k - ord(d)}; asserts pole-free (ord(a) >= ord(d))."""
    v = order(d)
    if v is None or k <= v:
        raise NeedMore(f"Denominator order {v} >= precision {k}")
    av = order(a)
    if av is not None and av < v:
        raise AssertionError(f"POLE detected on branch: ord(num)={av} < ord(den)={v}")
    return a.right_shift(v).mul_low(d.right_shift(v).inverse_series_trunc(k - v), k - v), k - v


def _xgcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = _xgcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def _bezout_coeffs(exps):
    g = exps[0]
    cs = [1]
    for e in exps[1:]:
        g2, u, v = _xgcd(g, e)
        cs = [c * u for c in cs] + [v]
        g = g2
    assert g == 1 and sum(c * e for c, e in zip(cs, exps)) == 1
    return cs


_STD_FIELD_CACHE = {}
_MOD_TO_STD_POWS = {}


def _std_field(deg):
    if deg not in _STD_FIELD_CACHE:
        K = fq_default_ctx(P, deg)
        RX = fq_default_poly_ctx(K)
        mod = tuple(int(c) for c in K.modulus().coeffs())
        _STD_FIELD_CACHE[deg] = (K, RX, mod)
    return _STD_FIELD_CACHE[deg]


def _embed_to_std_field(F, el_list_or_val):
    """Map an element of F (any defining modulus of degree d) into the canonical FLINT field F_std(d)."""
    d = F.deg
    K_std, RX_std, std_mod = _std_field(d)
    f_mod = tuple(int(c) for c in F.K.modulus().coeffs())
    if f_mod == std_mod:
        return K_std(el_list_or_val.to_list())
    key = (d, f_mod)
    if key not in _MOD_TO_STD_POWS:
        rts = RX_std([K_std(c) for c in f_mod]).roots()
        if not rts:
            raise ValueError(f"Field modulus {f_mod} has no root in F_{{p^{d}}}")
        g = rts[0][0]
        pows = [K_std(1)]
        for _ in range(d - 1):
            pows.append(pows[-1] * g)
        _MOD_TO_STD_POWS[key] = pows
    pows = _MOD_TO_STD_POWS[key]
    acc = K_std(0)
    for i, c in enumerate(el_list_or_val.to_list()):
        ci = int(c)
        if ci:
            acc = acc + pows[i] * ci
    return acc


def _normalize_branch_rescaling(q_tot, F, u_lead, y_coeffs, cut):
    """Normalize (u = c*s^q, y = sum y_i s^i) modulo uniformizer rescaling s -> lambda*s (lambda in F*).

    Constructs a canonical scaling-weight-1 unit alpha = prod a_k^{m_k} via a Bezout combination
    sum m_k e_k = 1 of q_tot and the minimal prefix of positive nonzero y-exponents < cut achieving
    gcd == 1, then divides c by alpha^q and each y_i by alpha^i.
    Raises ValueError if gcd(q_tot, {0 < i < cut : y_i != 0}) != 1 (non-primitive ramification).
    """
    if q_tot < 1 or u_lead.is_zero():
        raise ValueError(f"Invalid uniformizer leading term: q_tot={q_tot}, u_lead={u_lead}")
    exps = [q_tot]
    vals = [u_lead]
    g = q_tot
    for i in range(1, min(cut, len(y_coeffs))):
        ci = y_coeffs[i]
        if not ci.is_zero():
            ng = math.gcd(g, i)
            if ng < g:
                exps.append(i)
                vals.append(ci)
                g = ng
                if g == 1:
                    break
    if g != 1:
        raise ValueError(f"Non-primitive artificial ramification detected: gcd={g} for q={q_tot}")

    m_cs = _bezout_coeffs(exps)
    alpha = F.K(1)
    for a, m in zip(vals, m_cs):
        if m > 0:
            alpha = alpha * (a ** m)
        elif m < 0:
            alpha = alpha * ((F.K(1) / a) ** (-m))
    inv_alpha = F.K(1) / alpha
    c_norm = u_lead * (inv_alpha ** q_tot)
    y_norm = []
    pw = F.K(1)
    n_yc = len(y_coeffs)
    zero = F.K(0)
    for i in range(cut):
        ci = y_coeffs[i] if i < n_yc else zero
        y_norm.append(ci * pw if not ci.is_zero() else zero)
        pw = pw * inv_alpha
    return c_norm, y_norm


def _branch_full_fp_orbit(F, F2, emb, c_norm, y_norm):
    """Map (emb(g_F2), c_norm, y_norm) into the canonical FLINT field F_std(F.deg) and compute its
    full F_p-Frobenius orbit (completely invariant under choice of defining polynomial for F), verifying:
      1. Faithful F2 -> F field embedding (emb(g_F2) is a root of F2's modulus of exact degree F2.deg).
      2. Full residue-field orbit degree [F : F2] (rejects artificial residue-field inflation).
    """
    base_deg = F2.deg
    if F.deg % base_deg != 0:
        raise ValueError(f"Residue field degree {F.deg} not divisible by base degree {base_deg}")
    rel_deg = F.deg // base_deg
    K_std, _, _ = _std_field(F.deg)

    if base_deg > 1:
        emb_gen = emb(F2.K.gen())
        # Verify emb_gen satisfies F2's defining polynomial
        f2_mod = [int(c) for c in F2.K.modulus().coeffs()]
        acc = F.K(0)
        pw = F.K(1)
        for mc in f2_mod:
            if mc:
                acc = acc + F.K(mc) * pw
            pw = pw * emb_gen
        if not acc.is_zero():
            raise ValueError("Invalid base-field embedding: emb(gen_F2) is not a root of F2 modulus")
        cur_emb = _embed_to_std_field(F, emb_gen)
    else:
        cur_emb = K_std(1)

    cur_c = _embed_to_std_field(F, c_norm)
    cur_y = [_embed_to_std_field(F, x) if not x.is_zero() else K_std(0) for x in y_norm]
    fp_orbit = []
    for k in range(F.deg):
        fp_orbit.append((
            tuple(int(v) for v in cur_emb.to_list()),
            tuple(int(v) for v in cur_c.to_list()),
            tuple(tuple(int(v) for v in x.to_list()) for x in cur_y),
        ))
        if k + 1 < F.deg:
            cur_emb = cur_emb ** P
            cur_c = cur_c ** P
            cur_y = [x ** P if not x.is_zero() else x for x in cur_y]

    # Check faithful F2-embedding and F2-fixing Frobenius
    if fp_orbit[0][0] != fp_orbit[base_deg % F.deg][0]:
        raise ValueError("Base-field embedding image not fixed by F2-Frobenius")
    if len({fp_orbit[k][0] for k in range(base_deg)}) != base_deg:
        raise ValueError("Base-field embedding does not have full degree base_deg")

    # Check full residue-field orbit degree [F : F2] (prevents artificial residue-field inflation!)
    f2_orbit = {(fp_orbit[j * base_deg][1], fp_orbit[j * base_deg][2]) for j in range(rel_deg)}
    if len(f2_orbit) != rel_deg:
        raise ValueError(
            f"Artificial residue-field inflation detected: F2-orbit size {len(f2_orbit)} < [F:F2]={rel_deg}"
        )
    return fp_orbit


def validate_branches_strict(E_sh, F2, mu, brs, n):
    """Strict production branch-list validator (closing Codex F22, rescaling spoofing, and field inflation):
      1. Pure-monomial uniformizer u_s = c*s^q (c != 0, q >= 1) and exact residual E(u_s, y_s) == 0 mod s^n.
      2. Strict Hensel margin: H = ord(E_y(u_s, y_s)) with n > 2*H + 1 (certified cutoff cut = n - H).
      3. Primitive ramification: gcd({q} U {0 < i < cut : y_i != 0}) == 1.
      4. Uniformizer-rescaling normalization via Bezout scaling-weight-1 unit alpha.
      5. Canonical F_std(F.deg) embedding, faithful F2 embedding, and full residue-field orbit degree [F:F2].
      6. Pairwise distinctness modulo uniformizer rescaling AND F2-conjugation at common cutoff min(cut_a, cut_b).
      7. Exact ramification-weighted degree exhaustion: sum(q_i * F_i.deg) == mu * F2.deg.
    Returns H_list on success; raises ValueError on any violation.
    """
    if not brs:
        raise ValueError("Empty branch list")
    dE = [j * E_sh[j] for j in range(1, len(E_sh))]
    tot = 0
    H_list = []
    entries = []
    for br in brs:
        F = br["F"]
        q = br["q_tot"]
        u_s = br["u_s"]
        y_s = br["y_s"]
        if q < 1:
            raise ValueError(f"Invalid ramification index q_tot={q}")
        # Require centered branch y(0) == 0 in local shifted coordinates (closes Codex Push-3 B1)
        if not y_s[0].is_zero():
            raise ValueError(f"Uncentred branch detected: y(0)={y_s[0]} != 0")
        # Require pure-monomial uniformizer u_s = c * s^q (so all monomial-preserving rescalings are s -> lam*s)
        u_lead = u_s[q]
        if u_lead.is_zero() or u_s != F.RX([u_lead]).left_shift(q):
            raise ValueError("Non-monomial or zero uniformizer u_s on branch")
        if branch_eval(E_sh, br, n):
            raise ValueError("Branch residual E(u(s), y(s)) != 0 mod s^n")
        H = order(branch_eval(dE, br, n))
        if H is None or H < 0 or n <= 2 * H + 1:
            raise ValueError(f"Hensel margin failed: q={q}, H={H}, n={n}")
        cut = n - H
        y_cs = y_s.coeffs()[:cut]
        c_norm, y_norm = _normalize_branch_rescaling(q, F, u_lead, y_cs, cut)
        fp_orbit = _branch_full_fp_orbit(F, F2, br["emb"], c_norm, y_norm)
        H_list.append(H)
        entries.append((q, F.deg, cut, fp_orbit))
        tot += q * F.deg

    # Pairwise distinctness modulo uniformizer rescaling and F2-conjugation at common Hensel cutoff
    for i in range(len(entries)):
        qi, di, cut_i, orb_i = entries[i]
        for j in range(i + 1, len(entries)):
            qj, dj, cut_j, orb_j = entries[j]
            if (qi, di) == (qj, dj):
                L = min(cut_i, cut_j)
                sig_i = min((e_t, c_t, y_t[:L]) for (e_t, c_t, y_t) in orb_i)
                sig_j = min((e_t, c_t, y_t[:L]) for (e_t, c_t, y_t) in orb_j)
                if sig_i == sig_j:
                    raise ValueError(
                        f"Duplicate branch orbit modulo uniformizer rescaling & F2-conjugation: q={qi}, F_deg={di}"
                    )

    if tot != mu * F2.deg:
        raise ValueError(f"Ramification-weighted degree sum mismatch: {tot} != {mu * F2.deg}")
    return H_list


def run_f22_negative_selftest():
    """Active adversarial self-test directly exercising production `validate_branches_strict`
    (8 cases covering Codex Push-1 F22, Push-2 rescaling/inflation, and Push-3 B1 uncentred nonroot)."""
    from p4_puiseux import Fld, prime_field

    Fp = prime_field()
    K, RX = Fp.K, Fp.RX
    id_emb = lambda x: x

    # E1 = (y - u)(y - 2u) = 2u^2 - 3uy + y^2
    E1 = [RX([K(0), K(0), K(2)]), RX([K(0), K(P - 3)]), RX([K(1)])]
    b_y1 = {"F": Fp, "q_tot": 1, "u_s": RX([K(0), K(1)]), "y_s": RX([K(0), K(1)]), "emb": id_emb}
    b_y2 = {"F": Fp, "q_tot": 1, "u_s": RX([K(0), K(1)]), "y_s": RX([K(0), K(2)]), "emb": id_emb}

    # 1. Honest positive control: E1 = (y - u)(y - 2u)
    assert validate_branches_strict(E1, Fp, 2, [b_y1, b_y2], 64) == [1, 1]

    # 2. Exact duplicate branch injection: (s, s) twice
    try:
        validate_branches_strict(E1, Fp, 2, [b_y1, b_y1], 64)
        raise AssertionError("Failed to reject exact duplicate branch injection!")
    except ValueError:
        pass

    # 3. Artificial ramification injection: u = s^2, y = s^2, q = 2
    b_art = {"F": Fp, "q_tot": 2, "u_s": RX([K(0), K(0), K(1)]), "y_s": RX([K(0), K(0), K(1)]), "emb": id_emb}
    try:
        validate_branches_strict(E1, Fp, 2, [b_art], 64)
        raise AssertionError("Failed to reject artificial ramification injection!")
    except ValueError:
        pass

    # 4. Missing branch injection (Codex F22: E = y(y - u) missing y = 0)
    E_miss = [RX([]), RX([K(0), K(P - 1)]), RX([K(1)])]
    try:
        validate_branches_strict(E_miss, Fp, 2, [b_y1], 64)
        raise AssertionError("Failed to reject missing branch!")
    except ValueError:
        pass

    # 5. Insufficient Hensel margin (H = 1, n = 3 <= 2*1 + 1)
    try:
        validate_branches_strict(E1, Fp, 2, [b_y1, b_y2], 3)
        raise AssertionError("Failed to reject insufficient Hensel margin!")
    except ValueError:
        pass

    # 6. Uniformizer-rescaling spoofing (Codex Push-2 counterexample):
    #    E = (y^2 - u)(y^2 - 4u) = 4u^2 - 5u y^2 + y^4, mu = 4
    #    (s^2, s) and (s^2, -s) represent the SAME parabola via s -> -s!
    E_resc = [RX([K(0), K(0), K(4)]), RX([]), RX([K(0), K(P - 5)]), RX([]), RX([K(1)])]
    b_p1 = {"F": Fp, "q_tot": 2, "u_s": RX([K(0), K(0), K(1)]), "y_s": RX([K(0), K(1)]), "emb": id_emb}
    b_m1 = {"F": Fp, "q_tot": 2, "u_s": RX([K(0), K(0), K(1)]), "y_s": RX([K(0), K(P - 1)]), "emb": id_emb}
    b_p2 = {"F": Fp, "q_tot": 2, "u_s": RX([K(0), K(0), K(1)]), "y_s": RX([K(0), K(2)]), "emb": id_emb}
    try:
        validate_branches_strict(E_resc, Fp, 4, [b_p1, b_m1], 64)
        raise AssertionError("Failed to reject uniformizer-rescaling duplicate (s^2, s) vs (s^2, -s)!")
    except ValueError:
        pass
    # Positive companion on the same curve: distinct parabolas (s^2, s) and (s^2, 2s) MUST pass!
    assert validate_branches_strict(E_resc, Fp, 4, [b_p1, b_p2], 64) == [3, 3]

    # 7. Artificial residue-field inflation: F_p branch (s, s) lifted to F_{p^2} to fake degree 2
    F_quad = Fld(fq_default_ctx(P, 2))
    emb_fp_f2 = lambda x: F_quad.K(int(x.to_list()[0]) if x.to_list() else 0)
    b_infl = {
        "F": F_quad,
        "q_tot": 1,
        "u_s": F_quad.RX([F_quad.K(0), F_quad.K(1)]),
        "y_s": F_quad.RX([F_quad.K(0), F_quad.K(1)]),
        "emb": emb_fp_f2,
    }
    try:
        validate_branches_strict(E1, Fp, 2, [b_infl], 64)
        raise AssertionError("Failed to reject artificial residue-field inflation!")
    except ValueError:
        pass

    # 8. Uncentred nonroot injection (Codex Push-3 B1 counterexample):
    #    E = y(y - u), u = s, mu = 2, supplied with uncentred units y1 = 1 + s, y2 = 1 + 2s!
    b_unc1 = {"F": Fp, "q_tot": 1, "u_s": RX([K(0), K(1)]), "y_s": RX([K(1), K(1)]), "emb": id_emb}
    b_unc2 = {"F": Fp, "q_tot": 1, "u_s": RX([K(0), K(1)]), "y_s": RX([K(1), K(2)]), "emb": id_emb}
    assert branch_eval(E_miss, b_unc1, 64)[0] == K(1), "branch_eval failed to evaluate unit y series!"
    assert branch_eval(E_miss, b_unc2, 64)[0] == K(1), "branch_eval failed to evaluate unit y series!"
    try:
        validate_branches_strict(E_miss, Fp, 2, [b_unc1, b_unc2], 64)
        raise AssertionError("Failed to reject uncentred nonroot injection (Codex Push-3 B1)!")
    except ValueError:
        pass

    return True


def certify_branches_strict(E_sh, F2, mu, min_n=64, max_n=2048):
    """Extract and strictly certify all branches of E_sh over F2 via `validate_branches_strict`.
    Returns (brs, n, H_list).
    """
    n = max(64, min_n)
    while n <= max_n:
        brs = extract_branches(E_sh, F2, mu, n)
        if sum(br["q_tot"] * br["F"].deg for br in brs) == mu * F2.deg:
            try:
                H_list = validate_branches_strict(E_sh, F2, mu, brs, n)
                return brs, n, H_list
            except ValueError as ex:
                if "Hensel margin failed" not in str(ex):
                    raise
        n *= 2
    raise RuntimeError(f"Strict branch certification failed up to n={max_n}")


def image_rank(cuts, fields, brs, gen_lists, basefield):
    """Exact prime-field subalgebra image dimension inside prod F_i[[s]]/(s^{cut_i})."""
    total_dim = sum(c * f.deg for c, f in zip(cuts, fields))
    one = [f.RX([1]) for f in fields]
    actions = list(gen_lists)
    if basefield.deg > 1:
        actions.append([f.RX([br["emb"](basefield.K.gen())]) for f, br in zip(fields, brs)])

    def vector(vs):
        result = np.zeros(total_dim, dtype=np.int64)
        offset = 0
        for s, c, f in zip(vs, cuts, fields):
            for j, coeff in enumerate(s.coeffs()):
                if not coeff.is_zero():
                    cs = coeff.to_list()
                    result[offset + j * f.deg : offset + j * f.deg + len(cs)] = cs
            offset += c * f.deg
        return result

    basis_vecs = [vector(one).tolist()]
    frontier = [one]
    while frontier:
        cands = []
        cand_vecs = []
        for vs in frontier:
            for action in actions:
                nxt = [x.mul_low(a, c) for x, a, c in zip(vs, action, cuts)]
                cands.append(nxt)
                cand_vecs.append(vector(nxt).tolist())
        next_frontier = []
        chunk = max(256, total_dim)
        for s0 in range(0, len(cands), chunk):
            sub_cands = cands[s0 : s0 + chunk]
            sub_vecs = cand_vecs[s0 : s0 + chunk]
            rk_cur = len(basis_vecs)
            all_rows = basis_vecs + sub_vecs
            mat_T = nmod_mat(np.array(all_rows, dtype=np.int64).T.tolist(), P)
            R, new_rk = mat_T.rref()
            if new_rk > rk_cur:
                R_arr = np.array(R.tolist(), dtype=np.int64)
                for r_i in range(rk_cur, new_rk):
                    nz = np.flatnonzero(R_arr[r_i])
                    pcol = int(nz[0])
                    assert pcol >= rk_cur
                    ci = pcol - rk_cur
                    basis_vecs.append(sub_vecs[ci])
                    next_frontier.append(sub_cands[ci])
            if len(basis_vecs) == total_dim:
                return total_dim, total_dim
        frontier = next_frontier
    return len(basis_vecs), total_dim


def verify_nakayama_layer(brs, H_list, F2, mu, delta_tot):
    """Verify Codex AUDIT_CODEX_P4_PUSH.md §5 Nakayama layer criterion:
      1. Plane image at cut_i = H_i - e_i + 1 has codimension == delta_tot.
      2. Increasing cut_i -> cut_i + e_i increases plane-image dimension by exactly mu * F2.deg
         (equivalently, plane image spans J / u*J, giving full generic rank by Nakayama's lemma!).
    """
    fields = [br["F"] for br in brs]
    cuts0 = [H - br["q_tot"] + 1 for br, H in zip(brs, H_list)]
    cuts1 = [H + 1 for H in H_list]
    gens0 = [
        [br["u_s"].truncate(c) for br, c in zip(brs, cuts0)],
        [br["y_s"].truncate(c) for br, c in zip(brs, cuts0)],
    ]
    gens1 = [
        [br["u_s"].truncate(c) for br, c in zip(brs, cuts1)],
        [br["y_s"].truncate(c) for br, c in zip(brs, cuts1)],
    ]
    dim0, tot0 = image_rank(cuts0, fields, brs, gens0, F2)
    assert tot0 - dim0 == delta_tot, f"Plane delta mismatch: {tot0 - dim0} != {delta_tot}"
    dim1, tot1 = image_rank(cuts1, fields, brs, gens1, F2)
    assert tot1 - tot0 == mu * F2.deg
    assert dim1 - dim0 == mu * F2.deg, f"Nakayama layer failed: dim1-dim0={dim1 - dim0} != {mu * F2.deg}"
    return dim0, tot0, dim1


def eval_poly_in_u(K, rx, coeffs, r0_br, u, e, k):
    cs = [K(c) for c in coeffs]
    sh = taylor(cs, r0_br, K, len(cs))
    ec = u[e]
    cp = [K(1)]
    for _ in range(len(sh)):
        cp.append(cp[-1] * ec)
    vs = [K(0)] * (1 + (len(sh) - 1) * e) if sh else []
    for j, x in enumerate(sh):
        if not x.is_zero() and j * e < k:
            vs[j * e] = x * cp[j]
    return rx(vs).truncate(k)


def translate_ser(rx, K, f, tau, c_s, k):
    pw = [rx([K(1)])]
    for _ in range(4):
        pw.append(pw[-1].mul_low(c_s, k))
    g = []
    for j in range(5):
        acc = rx([])
        for i in range(j, 5):
            acc = (acc + (K(comb(i, j)) * f[i].mul_low(pw[i - j], k))).truncate(k)
        g.append(acc)
    tc = (tau + c_s.mul_low(f[3], k) + K(2) * f[4].mul_low(pw[2], k)).truncate(k)
    return g, tc


def invariants_ser(rx, K, f, tau, k):
    z4, f3, f2, f1, f0 = f[4], f[3], f[2], f[1], f[0]
    Fd = (K(3) * tau.mul_low(tau, k) - K(2) * f2.mul_low(tau, k)
          + f1.mul_low(f3, k) - K(4) * z4.mul_low(f0, k)).truncate(k)
    I = (K(12) * z4.mul_low(f0, k) - K(3) * f3.mul_low(f1, k) + f2.mul_low(f2, k)).truncate(k)
    J = (K(72) * z4.mul_low(f2, k).mul_low(f0, k)
         + K(9) * f3.mul_low(f2, k).mul_low(f1, k)
         - K(27) * z4.mul_low(f1, k).mul_low(f1, k)
         - K(27) * f3.mul_low(f3, k).mul_low(f0, k)
         - K(2) * f2.mul_low(f2, k).mul_low(f2, k)).truncate(k)
    inv27 = K(1) / K(27)
    Dc = (inv27 * (K(4) * I.mul_low(I, k).mul_low(I, k) - J.mul_low(J, k))).truncate(k)
    tb = (K(3) * tau - f2).truncate(k)
    S = (f3.mul_low(f3, k) - K(2) * z4.mul_low(f2, k) - K(2) * z4.mul_low(tau, k)).truncate(k)
    return Fd, Dc, I, J, tb, S


def th_ser(rx, K, g, tc, k):
    num = (tc.mul_low(tc, k) - g[2].mul_low(tc, k) + g[3].mul_low(g[1], k)).truncate(k)
    dn = g[4].mul_low(g[0], k).truncate(k)
    return num, dn


def eval_weierstrass_on_branch(el, br, n_prec):
    """Evaluate a Weierstrass element el = (pole, cs, n_el) on a certified branch br."""
    pole, cs, n_el = el
    F = br["F"]
    rx = F.RX
    u, y, e = br["u_s"], br["y_s"], br["q_tot"]
    ec = u[e]
    m_lim = min(n_prec, e * n_el)
    cp = [F.K(1)]
    for _ in range((m_lim - 1) // e + 1):
        cp.append(cp[-1] * ec)
    acc = rx([])
    yp = rx([F.K(1)])
    for j, poly in enumerate(cs):
        if poly:
            pcs = poly.coeffs()[: len(cp)]
            vs = [F.K(0)] * (1 + (len(pcs) - 1) * e) if pcs else []
            for k_i, x in enumerate(pcs):
                if not x.is_zero():
                    vs[k_i * e] = br["emb"](x) * cp[k_i]
            acc += rx(vs).mul_low(yp, m_lim)
        if j + 1 < len(cs):
            yp = yp.mul_low(y, m_lim)
    acc = acc.truncate(m_lim)
    ov = order(acc)
    if ov is None:
        return None, m_lim - e * pole, None
    net = ov - e * pole
    assert net >= 0, f"POLE detected in Weierstrass element on branch: ord={net}"
    # Divide by u^pole = (ec * s^e)^pole = ec^pole * s^(e*pole)
    known = m_lim - e * pole
    if pole > 0:
        inv_ec_p = (F.K(1) / ec) ** pole
        ser = inv_ec_p * acc.right_shift(e * pole)
    else:
        ser = acc
    return ser.truncate(known), known, net


def verify_L3_eps_diff_exact(c, t_bar, is_P, binf):
    """Exact verification in F2[z]/(X(z)) that:
      1. Reduced phase psi(z) is stationary at r0 (psi(r0) == 0).
      2. psi(rho), psi(rhobar) != 0 (N(psi) != 0 in F2).
      3. eps(rho) != eps(rhobar) (c1 coefficient of eps in F2[z]/(X(z)) is nonzero).
    Uses the corrected Paper 4 finite-chart sign +1/(25 - z) (AUDIT_CODEX_P4_PUSH.md §3).
    """
    K = c["F2"].K
    r0 = c["r0"]
    s6 = K(6) if is_P else K(P - 6)
    opp_s6 = K(P - 6) if is_P else K(6)

    def rx_mul(a, b):
        a0, a1 = a
        b0, b1 = b
        return (a0 * b0 - K(25) * a1 * b1, a0 * b1 + a1 * b0 - s6 * a1 * b1)

    def rx_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def rx_sub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def rx_inv(a):
        ac = (a[0] - s6 * a[1], -a[1])
        nrm = rx_mul(a, ac)
        assert nrm[1].is_zero() and not nrm[0].is_zero(), f"Non-unit in K[z]/(X): {a}"
        inv_n = K(1) / nrm[0]
        return (ac[0] * inv_n, ac[1] * inv_n)

    def const(v):
        return (v, K(0))

    z_el = (K(0), K(1))
    Or0 = r0 * r0 + opp_s6 * r0 + K(25)
    dOr0 = K(2) * r0 + opp_s6
    assert not Or0.is_zero() and not (r0 - K(25)).is_zero()

    if binf:
        o_val = K(1)
        alpha_val = -o_val * r0 * dOr0 / Or0
        c25 = K(0)
    else:
        o_val = t_bar if is_P else (c["beta"] - t_bar)
        alpha_val = r0 / (r0 - K(25)) - o_val * r0 * dOr0 / Or0
        c25 = K(1)

    psi_at_r0 = alpha_val / r0 + c25 / (K(25) - r0) + o_val * dOr0 / Or0
    assert psi_at_r0.is_zero(), f"Stationarity failed at r0: psi(r0) = {psi_at_r0}"

    inv_z = rx_inv(z_el)
    inv_z2 = rx_mul(inv_z, inv_z)
    inv_25 = rx_inv(rx_sub(const(K(25)), z_el))
    inv_25_2 = rx_mul(inv_25, inv_25)
    Oz = rx_add(rx_add(rx_mul(z_el, z_el), rx_mul(const(opp_s6), z_el)), const(K(25)))
    dOz = rx_add(rx_mul(const(K(2)), z_el), const(opp_s6))
    inv_Oz = rx_inv(Oz)
    inv_Oz2 = rx_mul(inv_Oz, inv_Oz)

    psi = rx_add(
        rx_add(rx_mul(const(alpha_val), inv_z), rx_mul(const(c25), inv_25)),
        rx_mul(const(o_val), rx_mul(dOz, inv_Oz)),
    )
    dpsi_O = rx_mul(rx_sub(rx_mul(const(K(2)), Oz), rx_mul(dOz, dOz)), inv_Oz2)
    dpsi = rx_add(
        rx_add(rx_mul(const(-alpha_val), inv_z2), rx_mul(const(c25), inv_25_2)),
        rx_mul(const(o_val), dpsi_O),
    )

    psi_conj = (psi[0] - s6 * psi[1], -psi[1])
    psi_norm = rx_mul(psi, psi_conj)
    assert psi_norm[1].is_zero() and not psi_norm[0].is_zero()
    inv_psi = rx_inv(psi)
    inv_psi2 = rx_mul(inv_psi, inv_psi)

    inv2 = K(1) / K(2)
    Alog = rx_add(rx_mul(const(-inv2), inv_z), inv_25)
    eps = rx_sub(rx_mul(dpsi, inv_psi2), rx_mul(Alog, inv_psi))
    return (not eps[1].is_zero()), str(psi_norm[0]), str(eps[0]), str(eps[1])


if __name__ == "__main__":
    assert run_f22_negative_selftest() is True
    print("p4_push2_common.py F22 negative self-test PASS (7/7 tests, incl. rescaling & field inflation).")
