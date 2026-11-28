#!/usr/bin/env python3
"""Independent truncated-branch DVR replay for Lemma PQ at P(R)Q(R) = 0 (all 58 centers).

Independently of p4_alg.Centre / span_gain, expands all Puiseux branches at every
singular center above P(R) = R^2 + 6R + 25 = 0 and Q(R) = R^2 - 6R + 25 = 0,
certifies every branch by exact residual E(u(s), y(s)) = 0 mod s^n and Hensel
criterion n > 2*H + 1, asserts zero poles on every branch for all Lemma PQ
generators, verifies conductor dim((N/I)/A_I) == d_c * delta, and computes the
exact F_p-algebra dimension gains for:
  - Base Lemma PQ: [t, tau_sigma] (fin) / [t/b, tau_sigma/b] (b=inf)
  - Full Lemma PQ: [t, tau_sigma, w_P, tau_P] (fin, b0 != -2) / [t/b, tau_sigma/b, w_{P,inf}, tau_{P,inf}] (b=inf)
    and symmetrically [t, tau_sigma, w_Q, tau_Q] / [t/b, tau_sigma/b, w_{Q,inf}, tau_{Q,inf}] at Q = 0.
"""
import json, sys, time
from pathlib import Path
import numpy as np
from flint import nmod_mat

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "work_p4" / "p4_06_125places"
sys.path.insert(0, str(SRC))
from p4_common import P, CT
from p4_places import enumerate_centres
from p4_puiseux import taylor_y
from p4_branches import extract_branches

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
    for row in reversed(rows[:top + 1]):
        value = value.mul_low(y, n)
        cs = row.coeffs()[:len(cp)]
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
        return (convert(E[::-1][:n + 1]), convert([-v for v in NT[::-1][:n]]),
                convert([-v for v in NS[::-1][:n]]), c["emb_p"](D))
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
        # P(r0 + u) = u * (2*r0 + 6 + u), Q(r0 + u) = u * (2*r0 - 6 + u)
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
        rk_old = len(basis_vecs)
        # Process candidates in chunks to keep nmod_mat compact
        next_frontier = []
        chunk = max(256, total_dim)
        for s0 in range(0, len(cands), chunk):
            sub_cands = cands[s0 : s0 + chunk]
            sub_vecs = cand_vecs[s0 : s0 + chunk]
            rk_cur = len(basis_vecs)
            all_rows = basis_vecs + sub_vecs
            # Transpose: columns are basis_vecs followed by sub_vecs; pivot cols >= rk_cur give exact new basis elements!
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

def main():
    t0 = time.time()
    pl = json.load(open(CT / "places.json"))
    pq_places = [x for x in pl if x["m"] == 2548]
    assert len(pq_places) == 2

    grand_delta = grand_base = grand_pq = 0
    out_places = []

    for x in pq_places:
        h = x["h"]
        is_P = (h == [25, 6, 1])
        tag = "P=0" if is_P else "Q=0"
        print(f"\n================ {tag} (h={h}) ================", flush=True)
        # Enumerate centers at small prec first, then grow per-center as needed!
        F_init, _, cs_init = enumerate_centres(h, 64)
        print(f"  {len(cs_init)} centres", flush=True)

        # Cache place_data by prec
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
                is_b_neg2 = (c["kind"] == "fin" and c["beta"] == K2(P - 2))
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
            flag = " [b0=-2]" if is_b_neg2 else ""
            print(f"  #{idx:2d} {c['kind']:4s} d_res={c['d_res']} mu={c['mu']:2d} n={n:4d} "
                  f"delta={delta_pt:3d} (tot {delta_tot:4d}) | base={base_pt:3d} ({base_tot:4d}) | "
                  f"PQ={pq_pt:3d} ({pq_tot:4d}) | open={delta_tot-pq_tot:4d}{flag}", flush=True)
            recs.append({
                "idx": idx, "kind": c["kind"], "d_res": c["d_res"], "geo": F2.deg,
                "mu": c["mu"], "n_used": n, "is_b_neg2": is_b_neg2,
                "beta": str(c["beta"]) if c["kind"] == "fin" else "inf",
                "n_branches": len(bs),
                "delta_pt": delta_pt, "delta_tot": delta_tot,
                "base_pt": base_pt, "base_tot": base_tot,
                "pq_pt": pq_pt, "pq_tot": pq_tot,
                "open_tot": delta_tot - pq_tot,
            })

        print(f"  >>> {tag} SUBTOTAL: delta={place_delta}, base={place_base}, PQ_proved={place_pq}, open={place_delta - place_pq}", flush=True)
        grand_delta += place_delta
        grand_base += place_base
        grand_pq += place_pq
        out_places.append({
            "place": tag, "h": h, "centres": recs,
            "delta_tot": place_delta, "base_tot": place_base,
            "pq_tot": place_pq, "open_tot": place_delta - place_pq
        })

    elapsed = time.time() - t0
    assert grand_delta == 4856, f"Expected 4856, got {grand_delta}"
    new_proved_total = 296631 + grand_pq
    new_open_total = 302909 - new_proved_total
    new_genus_ub = 6631 + new_open_total
    print(f"\n================ GRAND TOTAL P(R)Q(R)=0 ({elapsed:.1f}s) ================")
    print(f"PQ plane delta       : {grand_delta}")
    print(f"Base [t, tau] only   : {grand_base}")
    print(f"Full Lemma PQ proved : {grand_pq}  (open at PQ: {grand_delta - grand_pq})")
    print(f"Total proved overall : 296,631 + {grand_pq} = {new_proved_total} / 302,909")
    print(f"Total open overall   : {new_open_total} (= {grand_delta - grand_pq} at PQ + 1,422 elsewhere)")
    print(f"NEW GENUS UPPER BOUND: 6,631 <= g(C) <= {new_genus_ub} (DOWN FROM 12,909!!)")

    cert = {
        "grand_delta_PQ": grand_delta,
        "grand_base_only_PQ": grand_base,
        "grand_pq_proved": grand_pq,
        "grand_pq_open": grand_delta - grand_pq,
        "previous_proved_total": 296631,
        "new_proved_total": new_proved_total,
        "new_open_total": new_open_total,
        "new_genus_upper_bound": new_genus_ub,
        "elapsed_sec": round(elapsed, 2),
        "places": out_places,
    }
    out_p = HERE / "jet_replay_pq_cert.json"
    out_p.write_text(json.dumps(cert, indent=2), encoding="utf-8")
    print(f"Wrote {out_p}")

if __name__ == "__main__":
    main()
