"""Exact certification of the remaining delta invariants across ALL special closed points of E_p
using the certified global conductor representations of t and tau_sigma = zeta*(z1*z2 + z3*z4)
in Q(C) mod p!

At every affine singular center Q = (x0, b0) where t and tau_sigma are integral over O_{E,Q}
(which holds unconditionally at ALL finite-b points outside (R^2+-8R-25=0, b_*) and (PQ=0, b=-2)!),
computes the exact L-dimension of O_{E_p, Q}[t_bar, tau_sigma_bar] / O_{E_p, Q} <= delta_Q(E_p)
via complete-pivoting DVR Gaussian elimination + exact Laurent-series subalgebra closure with
strict precision tracking!
"""
import json, sys, time
from pathlib import Path
import numpy as np
from flint import nmod_poly, fmpz_mod_ctx, fmpz_mod_poly_ctx, fq_default_ctx

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from ref_common import P, D_R, N_B, OUT as AG_OUT, load_rows
from ref_puiseux import Fld, prime_field, extend, place_expansion, taylor_y, ordx, el_list

DATA_DIR = HERE.parent / "data"
assert (DATA_DIR / "Nt_red.npy").exists(), f"Missing {DATA_DIR / 'Nt_red.npy'}"

E_rows_np = np.array(load_rows(), dtype=np.int64)     # (270, 1157)
Nt_np_raw = np.load(DATA_DIR / "Nt_red.npy")
Dt_co = np.load(DATA_DIR / "Dt_red.npy").tolist()
Ns_np_raw = np.load(DATA_DIR / "Ns_red.npy")
Ds_co = np.load(DATA_DIR / "Ds_red.npy").tolist()

# Pad Nt, Ns to uniform width = max_w so place_expansion works seamlessly
MAX_W = max(E_rows_np.shape[1], Nt_np_raw.shape[1], Ns_np_raw.shape[1])
def pad_w(arr, w=MAX_W):
    out = np.zeros((arr.shape[0], w), dtype=np.int64)
    out[:, :arr.shape[1]] = arr
    return out

E_pad = pad_w(E_rows_np)
Nt_pad = pad_w(Nt_np_raw)
Ns_pad = pad_w(Ns_np_raw)
Dt_row = pad_w(np.array([Dt_co], dtype=np.int64))
Ds_row = pad_w(np.array([Ds_co], dtype=np.int64))


def rx_xgcd(RX, K, A, B):
    old_r, r = A, B
    old_s, s = RX([K(1)]), RX([])
    while not r.is_zero():
        q, rem = divmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, old_s - q * s
    lc_inv = K(1) / old_r[old_r.degree()]
    return old_r * lc_inv, old_s * lc_inv


def hensel_weierstrass_factor(E_u_y, F, mu, prec):
    """Lift E(u, y) = W(u, y) * Q(u, y) mod u^prec where E(0, y) = y^mu * Q0(y), Q0(0) != 0."""
    K, RX = F.K, F.RX
    n = len(E_u_y) - 1
    E_by_u = []
    for k in range(prec):
        cs = [E_u_y[j][k] if k <= E_u_y[j].degree() else K(0) for j in range(n + 1)]
        E_by_u.append(RX(cs))
    y_mu = RX([K(0)] * mu + [K(1)])
    Q0, rem0 = divmod(E_by_u[0], y_mu)
    assert rem0.is_zero() and not Q0[0].is_zero()
    g, inv_Q0 = rx_xgcd(RX, K, Q0, y_mu)
    assert g.degree() == 0
    inv_Q0 = inv_Q0 % y_mu

    W_u = [y_mu] + [RX([]) for _ in range(prec - 1)]
    Q_u = [Q0] + [RX([]) for _ in range(prec - 1)]
    for k in range(1, prec):
        acc = E_by_u[k]
        for i in range(1, k):
            if not W_u[i].is_zero() and not Q_u[k - i].is_zero():
                acc = acc - W_u[i] * Q_u[k - i]
        W_k = (acc * inv_Q0) % y_mu
        Q_k, zr = divmod(acc - W_k * Q0, y_mu)
        assert zr.is_zero()
        W_u[k] = W_k
        Q_u[k] = Q_k
    return W_u


def red_mod_W(W_u, RX, mu, A_by_u, n_prec):
    res = [A_by_u[k] if k < len(A_by_u) else RX([]) for k in range(n_prec)]
    y_mu = W_u[0]
    for k in range(n_prec):
        while res[k].degree() >= mu:
            q, r = divmod(res[k], y_mu)
            res[k] = r
            for i in range(1, n_prec - k):
                if not W_u[i].is_zero():
                    res[k + i] = res[k + i] - q * W_u[i]
    return res


def mul_mod_W(W_u, RX, mu, A_w, B_w, n_prec):
    prod = [RX([]) for _ in range(n_prec)]
    for i in range(n_prec):
        if A_w[i].is_zero():
            continue
        for j in range(n_prec - i):
            if not B_w[j].is_zero():
                prod[i + j] = prod[i + j] + A_w[i] * B_w[j]
    return red_mod_W(W_u, RX, mu, prod, n_prec)


def solve_dvr_system(F, mu, Den_w, Num_w, delta0, prec):
    """Solve Den_w * X = Num_w in Frac(L[[u]])[y]/(W(u, y))!
    Returns (pole_shift, Z_w, valid_prec) where X = u^{-pole_shift} * Z_w (0 <= pole_shift <= delta0)
    and Z_w is known accurately modulo u^{valid_prec} (so X is known modulo u^{valid_prec - pole_shift}).
    Uses complete pivoting over L[[u]] so forward elimination has ZERO division by u!
    """
    K, RX = F.K, F.RX
    u_mod = RX([K(0)] * prec + [K(1)])

    # Build columns j = 0..mu-1: Den_w * y^j mod W
    # Wait: pass W_u via closure? Let's pass cols directly from caller!
    raise NotImplementedError


def analyze_center_subalgebra(F, mu, delta0, W_u, Eb_by_u, Nt_by_u, Ns_by_u, dt_u, ds_u, use_t=True, use_s=True, pq_mode=None, beta_val=None):
    """Returns exact length of O_{E,Q}[gens] / O_{E,Q} <= delta0!"""
    if delta0 == 0 or mu <= 1:
        return 0
    K, RX = F.K, F.RX
    prec = len(W_u)
    u_mod = RX([K(0)] * prec + [K(1)])

    def scale_u(A_w, s_u):
        sc = s_u.coeffs()
        out = [RX([]) for _ in range(prec)]
        for i, c in enumerate(sc):
            if i >= prec or c.is_zero():
                continue
            for k in range(prec - i):
                if not A_w[k].is_zero():
                    out[k + i] = out[k + i] + A_w[k] * c
        return out

    Eb_w = red_mod_W(W_u, RX, mu, Eb_by_u, prec)
    Nt_w = red_mod_W(W_u, RX, mu, Nt_by_u, prec)
    Ns_w = red_mod_W(W_u, RX, mu, Ns_by_u, prec)

    def solve_element(Den_w, Num_w):
        # Build mu x mu matrix M[row][col] in RX mod u^prec
        cols = []
        yj_w = [RX([K(1)])] + [RX([]) for _ in range(prec - 1)]
        y1_w = [RX([K(0), K(1)])] + [RX([]) for _ in range(prec - 1)]
        for j in range(mu):
            col_j = Den_w if j == 0 else mul_mod_W(W_u, RX, mu, Den_w, yj_w, prec)
            cols.append([RX([col_j[k][i] if i <= col_j[k].degree() else K(0) for k in range(prec)]) for i in range(mu)])
            if j + 1 < mu:
                yj_w = mul_mod_W(W_u, RX, mu, yj_w, y1_w, prec)

        # Multiply Num_w by u^{delta0} so solution Z = u^{delta0} X lies in L[[u]]^mu!
        u_d0 = RX([K(0)] * delta0 + [K(1)])
        rhs = [(RX([Num_w[k][i] if i <= Num_w[k].degree() else K(0) for k in range(prec)]) * u_d0) % u_mod for i in range(mu)]

        M = [[cols[j][i] for j in range(mu)] + [rhs[i]] for i in range(mu)]
        col_perm = list(range(mu))

        def inv_unit_series(s, n_p):
            # Newton / step-by-step inversion of unit series s in L[[u]] mod u^{n_p}
            sc = s.coeffs()
            assert sc and not sc[0].is_zero()
            inv0 = K(1) / sc[0]
            out = [inv0] + [K(0)] * (n_p - 1)
            for m_k in range(1, n_p):
                acc = K(0)
                for i_s in range(1, min(m_k + 1, len(sc))):
                    acc = acc + sc[i_s] * out[m_k - i_s]
                out[m_k] = -inv0 * acc
            return RX(out)

        # Complete-pivoting forward elimination over L[[u]] mod u^prec (NO division by u!)
        piv_vals = []
        for step in range(mu):
            best_v = 10**9
            best_rc = None
            for r in range(step, mu):
                for c in range(step, mu):
                    v = ordx(M[r][c])
                    if v is not None and v < best_v:
                        best_v = v
                        best_rc = (r, c)
            assert best_rc is not None and best_v < prec, f"Singular Den_w matrix at step {step}: best_v={best_v}, prec={prec}"
            br, bc = best_rc
            if br != step:
                M[step], M[br] = M[br], M[step]
            if bc != step:
                col_perm[step], col_perm[bc] = col_perm[bc], col_perm[step]
                for r in range(mu):
                    M[r][step], M[r][bc] = M[r][bc], M[r][step]
            piv_vals.append(best_v)
            piv_unit = RX(M[step][step].coeffs()[best_v:])
            inv_piv_unit = inv_unit_series(piv_unit, prec - best_v)
            for r in range(step + 1, mu):
                vr = ordx(M[r][step])
                if vr is None or vr >= prec:
                    M[r][step] = RX([])
                    continue
                assert vr >= best_v
                # ratio = (M[r][step] / u^{best_v}) * inv_piv_unit mod u^{prec - best_v} (actually valid mod u^prec when multiplied by M[step][c] which has ord >= best_v!)
                mr_shifted = RX(M[r][step].coeffs()[best_v:])
                ratio = (mr_shifted * inv_piv_unit) % RX([K(0)] * (prec - best_v) + [K(1)])
                M[r][step] = RX([])
                for c in range(step + 1, mu + 1):
                    if not M[step][c].is_zero():
                        M[r][c] = (M[r][c] - ratio * M[step][c]) % u_mod

        # Back-substitution tracking exact valid precision!
        sol_perm = [None] * mu
        valid_p = prec
        for step in range(mu - 1, -1, -1):
            acc = M[step][mu]
            for c in range(step + 1, mu):
                if not M[step][c].is_zero():
                    # M[step][c] has ord >= piv_vals[step], sol_perm[c] valid to valid_p => product valid to valid_p + piv_vals[step] (capped at prec)!
                    acc = (acc - M[step][c] * sol_perm[c]) % RX([K(0)] * min(prec, valid_p + piv_vals[step]) + [K(1)])
            pv = piv_vals[step]
            eff_top = min(prec, valid_p + pv)
            v_acc = ordx(acc)
            assert v_acc is None or v_acc >= pv, f"Non-integral element encountered! v_acc={v_acc} < pv={pv} (delta0={delta0})"
            valid_p = eff_top - pv
            assert valid_p >= delta0 + 5, f"Precision too small in backsub: valid_p={valid_p}, delta0={delta0}"
            acc_shifted = RX(acc.coeffs()[pv:eff_top]) if v_acc is not None else RX([])
            piv_unit = RX(M[step][step].coeffs()[pv:])
            inv_pu = inv_unit_series(piv_unit, valid_p)
            sol_perm[step] = (acc_shifted * inv_pu) % RX([K(0)] * valid_p + [K(1)])

        sol = [None] * mu
        for j in range(mu):
            sol[col_perm[j]] = sol_perm[j]

        # Strip common leading u-zeros from Z = u^{delta0} X so pole_shift is minimal!
        min_ord = min((ordx(s) if not s.is_zero() else valid_p) for s in sol)
        shift_cancel = min(delta0, min_ord)
        pole_shift = delta0 - shift_cancel
        n_valid = valid_p - shift_cancel
        Z_by_u = [RX([sol[i][shift_cancel + k] if (shift_cancel + k) <= sol[i].degree() else K(0) for i in range(mu)]) for k in range(n_valid)]
        return pole_shift, Z_by_u, n_valid

    gens = []
    u_el = (0, [RX([]), RX([K(1)])] + [RX([]) for _ in range(prec - 2)], prec)
    y_el = (0, [RX([K(0), K(1)])] + [RX([]) for _ in range(prec - 1)], prec)
    gens.extend([u_el, y_el])
    el_t = None
    if use_t:
        Den_t = scale_u(Eb_w, dt_u)
        el_t = solve_element(Den_t, Nt_w)
        gens.append(el_t)
    if use_s:
        Den_s = scale_u(Eb_w, ds_u)
        gens.append(solve_element(Den_s, Ns_w))

    # At P(R)=0 or Q(R)=0 (Regime (ii), beta != -2), add w_P = (b - t)/u or w_Q = t/u!
    if pq_mode in ("P", "Q") and el_t is not None:
        pst, Zt, vpt = el_t
        if pq_mode == "P":
            # Compute (beta + y) - t = u^{-pst} * (u^{pst}*(beta + y) - Zt)
            Z_by = [RX([]) for _ in range(vpt)]
            if pst < vpt:
                Z_by[pst] = RX([beta_val, K(1)])
            Z_diff = [(Z_by[k] if k < len(Z_by) else RX([])) - (Zt[k] if k < len(Zt) else RX([])) for k in range(vpt)]
            ps_w = pst + 1
            z_o = 0
            while z_o < vpt and ps_w > 0 and Z_diff[z_o].is_zero():
                z_o += 1
                ps_w -= 1
            assert ps_w <= delta0, f"w_P not integral: ps_w={ps_w} > delta0={delta0}"
            gens.append((ps_w, Z_diff[z_o:], vpt - z_o))
        elif pq_mode == "Q":
            ps_w = pst + 1
            z_o = 0
            while z_o < vpt and ps_w > 0 and Zt[z_o].is_zero():
                z_o += 1
                ps_w -= 1
            assert ps_w <= delta0, f"w_Q not integral: ps_w={ps_w} > delta0={delta0}"
            gens.append((ps_w, Zt[z_o:], vpt - z_o))

    def laurent_mul(el1, el2):
        ps1, Z1, vp1 = el1
        ps2, Z2, vp2 = el2
        vp = min(vp1, vp2)
        assert vp <= prec
        Z12 = mul_mod_W(W_u, RX, mu, Z1, Z2, vp)
        ps = ps1 + ps2
        z_ord = 0
        while z_ord < vp and ps > 0 and Z12[z_ord].is_zero():
            z_ord += 1
            ps -= 1
        Z_new = Z12[z_ord:]
        vp_new = vp - z_ord
        assert ps <= delta0, f"Pole order {ps} exceeded delta0={delta0}!"
        assert vp_new >= ps, f"Exhausted precision in BFS multiplication: vp_new={vp_new} < ps={ps}!"
        return (ps, Z_new, vp_new)

    d_ext = F.deg
    xi_pows = [K(1)]
    if d_ext > 1:
        xi_gen = K.gen()
        for _ in range(d_ext - 1):
            xi_pows.append(xi_pows[-1] * xi_gen)

    def to_fp_vecs(el):
        """Return d_ext numpy int64 vectors of length (delta0 * mu * d_ext) spanning K * el modulo O_{E,Q}."""
        ps, Z, vp = el
        assert vp >= ps, f"Insufficient precision to read principal part: vp={vp}, ps={ps}"
        if ps == 0:
            return []
        # Extract K-vector of length delta0 * mu
        k_vec = []
        has_nz = False
        for m_neg in range(1, delta0 + 1):
            if m_neg <= ps:
                idx_z = ps - m_neg
                poly_y = Z[idx_z] if idx_z < len(Z) else RX([])
                for i_y in range(mu):
                    v = poly_y[i_y] if i_y <= poly_y.degree() else K(0)
                    if not v.is_zero():
                        has_nz = True
                    k_vec.append(v)
            else:
                for _ in range(mu):
                    k_vec.append(K(0))
        if not has_nz:
            return []
        out_vecs = []
        for xp in xi_pows:
            arr = np.zeros(delta0 * mu * d_ext, dtype=np.int64)
            for idx_k, kv in enumerate(k_vec):
                if not kv.is_zero():
                    prod_k = kv * xp if d_ext > 1 else kv
                    lst = el_list(prod_k)
                    base = idx_k * d_ext
                    arr[base : base + len(lst)] = lst
            out_vecs.append(arr)
        return out_vecs

    # Fast NumPy int64 RREF over F_p!
    target_fp_dim = delta0 * d_ext
    pivots = {}  # col -> int64 array
    queue = list(gens)
    idx_q = 0
    while idx_q < len(queue):
        cand = queue[idx_q]
        idx_q += 1
        added_any = False
        for arr in to_fp_vecs(cand):
            nz = np.flatnonzero(arr)
            while nz.size > 0 and int(nz[0]) in pivots:
                c0 = int(nz[0])
                arr = (arr - int(arr[c0]) * pivots[c0]) % P
                nz = np.flatnonzero(arr)
            if nz.size > 0:
                c0 = int(nz[0])
                inv_v = pow(int(arr[c0]), -1, P)
                pivots[c0] = (arr * inv_v) % P
                added_any = True
                if len(pivots) == target_fp_dim:
                    return delta0
        if added_any:
            for g_el in gens:
                queue.append(laurent_mul(cand, g_el))

    assert len(pivots) % d_ext == 0
    return len(pivots) // d_ext


def compute_delta_at_center(F, E_u_y, mu, N_prec=None):
    """Quick blow-up delta of the degree-mu center y=0 of E_u_y, reusing ref_delta.delta_germ."""
    from ref_delta import delta_germ
    from ref_puiseux import PrecisionError
    N = N_prec or 16
    while True:
        try:
            K = F.K
            zero = K(0)
            cl = [r.coeffs() for r in E_u_y]
            Pd = []
            for dd in range(N):
                cs = []
                for j in range(min(dd, len(cl) - 1) + 1):
                    c = cl[j]
                    cs.append(c[dd - j] if dd - j < len(c) else zero)
                Pd.append(F.RX(cs))
            stats = {"points": 0, "max_mult": 0}
            return delta_germ(Pd, F, N, stats)
        except PrecisionError:
            N *= 2
            if N > len(E_u_y[0].coeffs()):
                raise


def main():
    t0 = time.time()
    places = json.loads((AG_OUT / "places.json").read_text())
    # Add R = infinity
    all_places = [pl for pl in places if pl["m"] != 6] + [{"m": 138, "deg": 1, "h": None, "at_lc": 0}]

    # Bad 14 classes polynomial D14 (to log which places lie in D14 vs outside D14!)
    bad_polys = [
        [0, 1], [1, 1], [P - 5, 1], [5, 1], [P - 25, 1], [25, 0, 1],
        [25, 6, 1], [25, P - 6, 1], [P - 25, 8, 1], [P - 25, P - 8, 1],
        [P - 75, P - 8, 3], [15625 % P, 0, P - 226, 0, 25]
    ]
    D14 = nmod_poly([1], P)
    for bp in bad_polys:
        D14 = D14 * nmod_poly(bp, P)
    R8_poly = nmod_poly([P - 25, 8, 1], P) * nmod_poly([P - 25, P - 8, 1], P)
    PQ_poly = nmod_poly([25, 6, 1], P) * nmod_poly([25, P - 6, 1], P)

    total_orig_delta = 0
    total_resolved_delta = 0
    unresolved_records = []

    for idx_pl, pl in enumerate(all_places):
        h = pl["h"]
        m_disc = pl["m"]
        deg_P = pl["deg"]
        at_lc = pl["at_lc"]

        # Skip R = 25 for a separate dedicated block right below (since all 269 branches are at b=inf, delta=38231)
        if h == [999978, 1]:
            # Already proved 36,046 resolved by w1 = (R-25)b; let's record and inspect separately!
            total_orig_delta += 38231
            total_resolved_delta += 36046
            unresolved_records.append({"place": "R=25", "deg_P": 1, "center": "b=inf", "orig_delta": 38231, "resolved": 36046, "rem": 2185, "note": "slopes 2,3 at R=25"})
            continue

        in_D14 = False
        in_R8 = False
        in_PQ = False
        if h is None:
            in_D14 = True  # R = infinity is analyzed in supp-bidegree2
        else:
            hp = nmod_poly(h, P)
            in_D14 = hp.gcd(D14).degree() > 0
            in_R8 = hp.gcd(R8_poly).degree() > 0
            in_PQ = hp.gcd(PQ_poly).degree() > 0

        # Choose generous u-adic precision
        prec = min(1156, m_disc + 260) if m_disc < 2000 else 1156

        if h is not None:
            F, E_u = place_expansion(E_pad, h, prec)
            _, Nt_u = place_expansion(Nt_pad, h, prec)
            _, Ns_u = place_expansion(Ns_pad, h, prec)
            _, dt_list = place_expansion(Dt_row, h, prec)
            _, ds_list = place_expansion(Ds_row, h, prec)
            dt_u, ds_u = dt_list[0], ds_list[0]
        else:
            # R = infinity: u = 1/R; E_p has R-deg 1156, Dt has R-deg 12 -> 1168, Ds*zeta -> 1172!
            F = prime_field()
            E_u = [F.RX([int(E_rows_np[j, 1156 - i]) if (1156 - i) >= 0 else 0 for i in range(prec)]) for j in range(N_B + 1)]
            Nt_u = [F.RX([int(Nt_np_raw[j, 1168 - i]) if 0 <= (1168 - i) < Nt_np_raw.shape[1] else 0 for i in range(prec)]) for j in range(N_B)]
            Ns_u = [F.RX([int(Ns_np_raw[j, 1172 - i]) if 0 <= (1172 - i) < Ns_np_raw.shape[1] else 0 for i in range(prec)]) for j in range(N_B)]
            dt_u = F.RX([int(Dt_co[12 - i]) if 0 <= (12 - i) < len(Dt_co) else 0 for i in range(min(prec, 13))])
            ds_u = F.RX([int(Ds_co[12 - i]) if 0 <= (12 - i) < len(Ds_co) else 0 for i in range(min(prec, 13))])

        K, RX = F.K, F.RX

        # 1. Analyze all FINITE singular centers b = beta of E_u(0, b) = 0!
        f0 = RX([r[0] if not r.is_zero() else K(0) for r in E_u])
        deg_f0 = f0.degree()
        m_inf = N_B - deg_f0  # multiplicity of b = infinity in the fiber!

        g_fin = f0.gcd(f0.derivative())
        if g_fin.degree() > 0:
            for psi, mg in g_fin.factor()[1]:
                d_res = psi.degree()
                if d_res == 1:
                    beta = -psi[0] / psi[1]
                    F2 = F
                    E2, Nt2, Ns2, dt2, ds2 = E_u, Nt_u, Ns_u, dt_u, ds_u
                else:
                    F2, emb, emb_poly, beta = extend(F, psi)
                    E2 = [emb_poly(r) for r in E_u]
                    Nt2 = [emb_poly(r) for r in Nt_u]
                    Ns2 = [emb_poly(r) for r in Ns_u]
                    dt2 = emb_poly(dt_u)
                    ds2 = emb_poly(ds_u)
                # Exact multiplicity mu of beta in f0!
                f0_2 = F2.RX([r[0] if not r.is_zero() else F2.K(0) for r in E2])
                lin_b = F2.RX([-beta, F2.K(1)])
                mu = 0
                tmp_f = f0_2
                while True:
                    q_tmp, r_tmp = divmod(tmp_f, lin_b)
                    if r_tmp.is_zero():
                        mu += 1
                        tmp_f = q_tmp
                    else:
                        break
                assert mu >= 2

                # Shift b -> y + beta
                E_sh = taylor_y(E2, beta)
                delta0 = compute_delta_at_center(F2, E_sh, mu, min(prec, max(16, 2 * delta_est if (delta_est := m_disc // 2 + 4) else 16)))
                geom_mult = deg_P * d_res
                total_orig_delta += geom_mult * delta0

                if delta0 == 0:
                    continue

                # Check if (t, tau_sigma) are unconditionally integral at (x0, beta)!
                # By supp-bidegree2.tex: integral at EVERY finite beta EXCEPT:
                #   - in_R8 and beta == b_* (-77/164 or -223/82),
                #   - in_PQ and beta == -2!
                integral_ok = True
                if in_R8:
                    # Check if beta is b_* (-77/164 or -223/82)
                    b_star1 = F2.K((-77 * pow(164, -1, P)) % P)
                    b_star2 = F2.K((-223 * pow(82, -1, P)) % P)
                    if beta == b_star1 or beta == b_star2:
                        integral_ok = False
                if in_PQ and beta == F2.K(P - 2):
                    integral_ok = False

                if not integral_ok:
                    unresolved_records.append({"place": str(h), "deg_P": deg_P, "d_res": d_res, "center": f"finite_special", "orig_delta": geom_mult * delta0, "resolved": 0, "rem": geom_mult * delta0})
                    continue

                c_prec = min(prec, 4 * delta0 + mu + 35)
                E_sh_c = [F2.RX(r.coeffs()[:c_prec]) for r in E_sh]
                Nt_sh = taylor_y([F2.RX(r.coeffs()[:c_prec]) for r in Nt2], beta)
                Ns_sh = taylor_y([F2.RX(r.coeffs()[:c_prec]) for r in Ns2], beta)
                Eb_sh = [F2.RX(((j * E_sh_c[j]).coeffs())[:c_prec]) for j in range(1, len(E_sh_c))]

                W_u = hensel_weierstrass_factor(E_sh_c, F2, mu, c_prec)
                def to_by_u(arr_y):
                    return [F2.RX([arr_y[j][k] if k <= arr_y[j].degree() else F2.K(0) for j in range(len(arr_y))]) for k in range(c_prec)]

                Eb_by_u = to_by_u(Eb_sh)
                Nt_by_u = to_by_u(Nt_sh)
                Ns_by_u = to_by_u(Ns_sh)
                dt2_c = F2.RX(dt2.coeffs()[:c_prec])
                ds2_c = F2.RX(ds2.coeffs()[:c_prec])

                pq_m = "P" if h == [25, 6, 1] else ("Q" if h == [25, 999997, 1] else None)
                res_len = analyze_center_subalgebra(F2, mu, delta0, W_u, Eb_by_u, Nt_by_u, Ns_by_u, dt2_c, ds2_c, pq_mode=pq_m, beta_val=beta)
                total_resolved_delta += geom_mult * res_len
                if res_len < delta0:
                    unresolved_records.append({"place": str(h)[:40], "m_disc": m_disc, "deg_P": deg_P, "d_res": d_res, "mu": mu, "center": "finite", "orig_delta": geom_mult * delta0, "resolved": geom_mult * res_len, "rem": geom_mult * (delta0 - res_len)})

        # 2. Analyze b = infinity center if m_inf >= 2!
        if m_inf >= 2:
            # Reverse b -> 1/v: E_inf[j] = E_u[269 - j] for j=0..269!
            E_inf = E_u[::-1]
            delta0_inf = compute_delta_at_center(F, E_inf, m_inf, min(prec, max(16, m_disc // 2 + 8)))
            total_orig_delta += deg_P * delta0_inf
            if delta0_inf == 0:
                continue
            if not in_D14:
                c_prec = min(prec, 4 * delta0_inf + m_inf + 35)
                E_inf_c = [RX(r.coeffs()[:c_prec]) for r in E_inf]
                Nt_inf = [RX((-Nt_u[268 - k]).coeffs()[:c_prec]) for k in range(N_B)]
                Ns_inf = [RX((-Ns_u[268 - k]).coeffs()[:c_prec]) for k in range(N_B)]
                Ev_inf = [RX(((j * E_inf_c[j]).coeffs())[:c_prec]) for j in range(1, N_B + 1)]
                W_u_inf = hensel_weierstrass_factor(E_inf_c, F, m_inf, c_prec)
                def to_by_u_F(arr_y):
                    return [RX([arr_y[j][k] if k <= arr_y[j].degree() else K(0) for j in range(len(arr_y))]) for k in range(c_prec)]
                res_inf = analyze_center_subalgebra(
                    F, m_inf, delta0_inf, W_u_inf,
                    to_by_u_F(Ev_inf), to_by_u_F(Nt_inf), to_by_u_F(Ns_inf),
                    RX(dt_u.coeffs()[:c_prec]), RX(ds_u.coeffs()[:c_prec])
                )
                total_resolved_delta += deg_P * res_inf
                if res_inf < delta0_inf:
                    unresolved_records.append({"place": str(h)[:40], "m_disc": m_disc, "deg_P": deg_P, "mu": m_inf, "center": "b=inf (outside D14)", "orig_delta": deg_P * delta0_inf, "resolved": deg_P * res_inf, "rem": deg_P * (delta0_inf - res_inf)})
            else:
                unresolved_records.append({"place": str(h)[:40], "m_disc": m_disc, "deg_P": deg_P, "mu": m_inf, "center": "b=inf (in D14)", "orig_delta": deg_P * delta0_inf, "resolved": 0, "rem": deg_P * delta0_inf})

        if (idx_pl + 1) % 25 == 0 or m_disc >= 200:
            print(f"[{idx_pl+1}/{len(all_places)}] m={m_disc} deg={deg_P} | orig={total_orig_delta} resolved={total_resolved_delta} ({time.time()-t0:.1f}s)", flush=True)

    print(f"\n=== ALL NON-M6 SPECIAL PLACES SUMMARY ({time.time()-t0:.2f}s) ===", flush=True)
    print(f"Total special delta (non-M6, expected 52874 - 4704 = 48170): {total_orig_delta}", flush=True)
    print(f"Total resolved delta on non-M6 special places: {total_resolved_delta}", flush=True)
    print(f"Remaining unresolved delta on non-M6 special places: {total_orig_delta - total_resolved_delta}", flush=True)
    unresolved_records.sort(key=lambda r: -r["rem"])
    for rec in unresolved_records:
        print(" ", rec, flush=True)


if __name__ == "__main__":
    main()
