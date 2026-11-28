#!/usr/bin/env python3
"""Fresh independent truncated-branch DVR certification for Theorem PQ-All across all 58 PQ=0 centers,
plus Weierstrass engine (p4_alg.span_gain_lazy) cross-check on representative finite R2/R3 centers.

Certifies:
  - Every branch at every one of the 58 centers above P(R) = R^2+6R+25 = 0 and Q(R) = R^2-6R+25 = 0:
      * sum(q_tot * F.deg) == mu * F2.deg  (ramification-weighted branch completeness)
      * E(u(s), y(s)) == 0 mod s^n         (exact curve residual)
      * n > 2*H + 1                        (strict Hensel derivative criterion)
      * ord(num) >= ord(den) on all branches for all Theorem PQ-All generators (zero poles)
      * exact plane delta = total_dim - dim(im A) matches T5 / P4-06
  - Exact base [t, tau_sigma] (resp. [t/b, tau_sigma/b]) gains match T5_master_certificate.json (3,192)
  - Exact Theorem PQ-All gains with [V/pi, tau_sigma/pi] (fin, b_bar != -2) and
    [V/(b*pi), tau_sigma/(b*pi)] (b = inf).
"""
import hashlib
import json
import sys
import time
from pathlib import Path
import numpy as np
from flint import nmod_mat

sys.dont_write_bytecode = True
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
sys.path.insert(0, str(T5_LIB))
import flint
flint.ctx.threads = 1

from p4_common import P, CT
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_puiseux import taylor_y
from p4_branches import extract_branches
from p4_alg import span_gain_lazy, PrecisionExhausted

HERE = Path(__file__).resolve().parent
OUT_DIR = HERE / "certs"
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT = OUT_DIR / "pq_all_dvr_cert.json"


class NeedMore(Exception):
    pass


def order(f):
    return next((i for i, x in enumerate(f.coeffs()) if not x.is_zero()), None)


def branch_eval(rows, br, n):
    F = br["F"]
    rx = F.RX
    u, y = br["u_s"], br["y_s"]
    e = br["q_tot"]
    assert u == rx([u[e]]).left_shift(e)
    ec = u[e]
    cp = [F.K(1)]
    for _ in range((n - 1) // e):
        cp.append(cp[-1] * ec)
    oy = order(y)
    top = (n - 1) // (oy if oy else n)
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


def branch_pq_gens(c, is_P, is_b_neg2, br, rows, n):
    F = br["F"]
    rx, K = F.RX, F.K
    u, y, e = br["u_s"], br["y_s"], br["q_tot"]
    E, NT, NS, D = rows
    dE = [j * E[j] for j in range(1, len(E))]
    Hpoly = branch_eval(dE, br, n)
    H = order(Hpoly)
    if H is None or n <= 2 * H + 1:
        raise NeedMore
    if branch_eval(E, br, n):
        raise AssertionError("branch fails E(u,y)=0 mod s^n")
    available = n - H
    den = Hpoly.mul_low(branch_eval([D], br, n), available)
    hd = order(den)
    if hd is None or available <= hd:
        raise NeedMore
    known = available - hd
    cutoff = H - e + 1
    assert cutoff > 0
    if known < cutoff + e:
        raise NeedMore

    def exact_quot(a, d, k):
        v = order(d)
        if v is None or k <= v:
            raise NeedMore
        av = order(a)
        assert av is None or av >= v, f"POLE detected on branch: ord(num)={av} < ord(den)={v}"
        return a.right_shift(v).mul_low(d.right_shift(v).inverse_series_trunc(k - v), k - v), k - v

    T, kT = exact_quot(branch_eval(NT, br, n).truncate(available), den, available)
    S, kS = exact_quot(branch_eval(NS, br, n).truncate(available), den, available)
    assert kT >= cutoff and kS >= cutoff

    gens_out = [u.truncate(cutoff), y.truncate(cutoff), T.truncate(cutoff), S.truncate(cutoff)]
    if not is_b_neg2:
        r0_br = br["emb"](c["r0"])
        sign6 = K(6) if is_P else K(P - 6)
        pq_s = (u.mul_low(rx([K(2) * r0_br + sign6]) + u, known)).truncate(known)
        if c["kind"] == "fin":
            if is_P:
                num_w = (rx([br["emb"](c["beta"])]) + y - T).truncate(known)
            else:
                num_w = T.truncate(known)
        else:
            if is_P:
                num_w = (rx([K(1)]) - T).truncate(known)
            else:
                num_w = T.truncate(known)
        w_el, kw = exact_quot(num_w, pq_s, known)
        tau_pq, kt = exact_quot(S, pq_s, known)
        if min(kw, kt) < cutoff:
            raise NeedMore
        gens_out.extend([w_el.truncate(cutoff), tau_pq.truncate(cutoff)])
    return cutoff, gens_out, H, hd


def image_rank(branches, gen_indices, basefield):
    cuts = [b[0] for b in branches]
    fields = [br["F"] for _, _, _, _, br in branches]
    total_dim = sum(c * f.deg for c, f in zip(cuts, fields))
    one = [f.RX([1]) for f in fields]
    actions = [[data[i] for _, data, _, _, _ in branches] for i in gen_indices]
    if basefield.deg > 1:
        actions.append([f.RX([br["emb"](basefield.K.gen())]) for f, (_, _, _, _, br) in zip(fields, branches)])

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


def weierstrass_crosscheck(h, is_P, target_deltas=(1, 6, 20, 36, 63, 66)):
    """Cross-check Theorem PQ-All gains via T5's hardened Weierstrass engine p4_alg.span_gain_lazy."""
    F, data, cs = enumerate_centres(h, WID)
    checks = []
    seen_d = set()
    for idx, c in enumerate(cs):
        if c["kind"] != "fin" or c["d_res"] != 1:
            continue
        K2 = c["F2"].K
        if c["beta"] == K2(P - 2):
            continue
        # Test one representative per delta in target_deltas
        d_est = None
        if c["mu"] == 3 and 1 not in seen_d:
            d_est = 1
        elif c["mu"] == 6 and 6 not in seen_d:
            d_est = 6
        elif c["mu"] == 9 and 36 not in seen_d:
            d_est = 36
        elif c["mu"] == 10 and 20 not in seen_d:
            d_est = 20
        elif c["mu"] == 12 and 66 not in seen_d:
            d_est = 66
        elif c["mu"] == 21 and 63 not in seen_d:
            d_est = 63
        else:
            continue
        kp = 2 * d_est + 4
        cp = max(10 * d_est + 4 * c["mu"] + 200, 300)
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
        # pi = P(r0 + u) = u * (2*r0 + 6 + u)  (or -6 for Q)
        sign6 = K2(6) if is_P else K2(P - 6)
        lin = C.add(C.const(K2(2) * c["r0"] + sign6), C.u_pow(1))
        pi_el = C.mul(C.u_pow(1), lin)
        if is_P:
            b_el = C.add(C.const(c["beta"]), C.y_el())
            V_el = C.sub(b_el, te)
        else:
            V_el = te
        w_el = C.div(V_el, pi_el, kp + 8)
        tau_pi = C.div(se, pi_el, kp + 8)
        base_g = span_gain_lazy(C, [te, se], d_est, kp)
        pq_g = span_gain_lazy(C, [te, se, w_el, tau_pi], d_est, kp)
        seen_d.add(d_est)
        checks.append({
            "idx": idx, "mu": c["mu"], "beta": str(c["beta"]),
            "base_weierstrass": base_g, "pq_weierstrass": pq_g,
        })
        if len(seen_d) == len(target_deltas):
            break
    return checks


def main():
    t0 = time.time()
    pl = json.load(open(CT / "places.json"))
    pq_places = [x for x in pl if x["m"] == 2548]
    assert len(pq_places) == 2

    grand_delta = grand_base = grand_pq = 0
    grand_fin_new = grand_inf_new = 0
    out_places = []

    for x in pq_places:
        h = x["h"]
        is_P = h == [25, 6, 1]
        tag = "P=0" if is_P else "Q=0"
        print(f"\n================ {tag} (h={h}) ================", flush=True)
        _, _, cs_init = enumerate_centres(h, 64)
        print(f"  {len(cs_init)} centres", flush=True)

        data_cache = {}

        def get_centres(prec):
            if prec not in data_cache:
                data_cache[prec] = enumerate_centres(h, prec)
            return data_cache[prec]

        place_delta = place_base = place_pq = 0
        recs = []

        for idx in range(len(cs_init)):
            n = 64
            while True:
                _, data, cs = get_centres(n)
                c = cs[idx]
                F2 = c["F2"]
                K2 = F2.K
                is_b_neg2 = c["kind"] == "fin" and c["beta"] == K2(P - 2)
                rows = local_rows(data, c, n)
                try:
                    raw_brs = extract_branches(rows[0], F2, c["mu"], n)
                    assert sum(br["q_tot"] * br["F"].deg for br in raw_brs) == c["mu"] * F2.deg
                    bs = [(*branch_pq_gens(c, is_P, is_b_neg2, br, rows, n), br) for br in raw_brs]
                    break
                except (NeedMore, Exception) as ex:
                    if isinstance(ex, AssertionError):
                        raise
                    n *= 2
                    if n > 2048:
                        raise RuntimeError(f"Precision > 2048 at {tag} #{idx}: {ex}")

            dim_A, total_dim = image_rank(bs, [0, 1], F2)
            assert (total_dim - dim_A) % F2.deg == 0
            delta_tot = total_dim - dim_A
            delta_pt = delta_tot // F2.deg

            dim_base, _ = image_rank(bs, [0, 1, 2, 3], F2)
            base_tot = dim_base - dim_A
            assert base_tot % F2.deg == 0
            base_pt = base_tot // F2.deg

            if is_b_neg2:
                pq_tot = base_tot
                pq_pt = base_pt
            else:
                dim_pq, _ = image_rank(bs, [0, 1, 2, 3, 4, 5], F2)
                pq_tot = dim_pq - dim_A
                assert pq_tot % F2.deg == 0
                pq_pt = pq_tot // F2.deg

            place_delta += delta_tot
            place_base += base_tot
            place_pq += pq_tot
            if c["kind"] == "fin":
                grand_fin_new += pq_tot - base_tot
            else:
                grand_inf_new += pq_tot - base_tot

            flag = " [b0=-2 R0]" if is_b_neg2 else (" [b=inf]" if c["kind"] == "binf" else "")
            print(
                f"  #{idx:2d} {c['kind']:4s} d_res={c['d_res']} mu={c['mu']:2d} n={n:4d} "
                f"delta={delta_pt:3d} ({delta_tot:4d}) | base={base_pt:3d} ({base_tot:4d}) | "
                f"PQ-All={pq_pt:3d} ({pq_tot:4d}) | +{pq_tot - base_tot:3d} | open={delta_tot - pq_tot:3d}{flag}",
                flush=True,
            )
            recs.append({
                "idx": idx, "kind": c["kind"], "d_res": c["d_res"], "geo": F2.deg,
                "mu": c["mu"], "n_used": n, "is_b_neg2": is_b_neg2,
                "beta": str(c["beta"]) if c["kind"] == "fin" else "inf",
                "n_branches": len(bs),
                "max_H": max(b[2] for b in bs), "max_hd": max(b[3] for b in bs),
                "delta_pt": delta_pt, "delta_tot": delta_tot,
                "base_pt": base_pt, "base_tot": base_tot,
                "pq_pt": pq_pt, "pq_tot": pq_tot,
                "new_over_t5": pq_tot - base_tot,
                "open_tot": delta_tot - pq_tot,
            })

        # Weierstrass engine cross-check on 6 representative finite centers per place!
        print(f"  Running p4_alg.span_gain_lazy Weierstrass cross-check on {tag}...", flush=True)
        w_checks = weierstrass_crosscheck(h, is_P)
        by_idx = {r["idx"]: r for r in recs}
        for wc in w_checks:
            r = by_idx[wc["idx"]]
            assert wc["base_weierstrass"] == r["base_pt"], (tag, wc, r)
            assert wc["pq_weierstrass"] == r["pq_pt"], (tag, wc, r)
            print(f"    Weierstrass match #{wc['idx']} (mu={wc['mu']}, d={r['delta_pt']}): base={wc['base_weierstrass']}, pq={wc['pq_weierstrass']} OK", flush=True)

        print(f"  >>> {tag} SUBTOTAL: delta={place_delta}, base={place_base}, PQ-All={place_pq}, new_over_T5=+{place_pq - place_base}, open={place_delta - place_pq}", flush=True)
        grand_delta += place_delta
        grand_base += place_base
        grand_pq += place_pq
        out_places.append({
            "place": tag, "h": h, "centres": recs,
            "weierstrass_crosschecks": w_checks,
            "delta_tot": place_delta, "base_tot": place_base,
            "pq_tot": place_pq, "new_over_t5": place_pq - place_base,
            "open_tot": place_delta - place_pq,
        })

    elapsed = time.time() - t0
    assert grand_delta == 4856
    assert grand_base == 3192
    assert grand_pq - grand_base == grand_fin_new + grand_inf_new

    cert = {
        "theorem": "Theorem PQ-All (58 centers over P(R)Q(R)=0)",
        "prime": P,
        "grand_delta_PQ": grand_delta,
        "grand_base_T5_PQ": grand_base,
        "grand_pq_all_proved": grand_pq,
        "new_over_T5_total": grand_pq - grand_base,
        "new_over_T5_finite": grand_fin_new,
        "new_over_T5_binf": grand_inf_new,
        "grand_pq_open": grand_delta - grand_pq,
        "elapsed_sec": round(elapsed, 2),
        "places": out_places,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({elapsed:.1f}s): PQ-All={grand_pq}/{grand_delta} (+{grand_pq - grand_base} over T5: +{grand_fin_new} fin, +{grand_inf_new} binf). Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
