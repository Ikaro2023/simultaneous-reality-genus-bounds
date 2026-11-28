#!/usr/bin/env python3
"""Production DVR certification for Paper 4 Exact Genus Push-3 Stream 2:
ALL 4 exceptional PQ = 0 centres (24/24 remaining open units closed -> 0 open!):

  1. PQ-inf (b = inf, d = 326, 2 centres: P=0 #28 and Q=0 #28):
       Push-2: 325/326 -> Push-3: 326/326 (+4/4 units, open = 0)
       Single new all-valuation generator: pi / w

  2. PQ-b0  (b = 0, d = 404, 2 centres: P=0 #24 and Q=0 #22):
       Push-2: 399/404 -> Push-3: 404/404 (+20/20 units, open = 0)
       Three new all-valuation generators:
         - pi * thR
         - Dc / (pi + Dc^2)
         - grb1 / (Fd + grb1^2)

For EVERY ONE of the 4 centres:
  1. Active 7/7 adversarial F22 negative self-test on `validate_branches_strict`.
  2. Strict F22 branch certification (pure-monomial u_s = c*s^q, E(u_s,y_s)=0 mod s^n,
     n > 2H+1, primitive ramification, Bezout uniformizer-rescaling normalization,
     full residue-field orbit degree [F:F2], distinct orbits mod rescaling & F2-conjugation,
     exact degree exhaustion sum q_i deg F_i = mu deg F_2).
  3. Nakayama layer verification (plane codim == delta_tot AND layer gain == mu * F2.deg).
  4. Exact verification of reduced cubic configurations and monic Ferrari cubic F_fer(tau/pi) = 0
     on EVERY branch.
  5. Exact reproduction of frozen T5 base, Push-1 (PQ-All), and Push-2 (PQ-inf / PQ-b0) DVR ranks,
     followed by exact Push-3 DVR rank closure to delta_pt (open = 0) with pole-free branch
     orders and positive precision surplus on every generator and every branch.

Writes: certs/push3_stream2_cert.json
"""
import hashlib
import json
import sys
import time
from pathlib import Path
from flint import fq_default_poly_ctx

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
T5_LIB = HERE.parent / "T5_paper4_genus_6631" / "lib"
PUSH2 = HERE.parent / "p4_genus_push2_20261128"
sys.path.insert(0, str(T5_LIB))
sys.path.insert(0, str(HERE))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import enumerate_centres
from p4_gens import TRIP
from p4_push3_common import (
    NeedMore,
    order,
    branch_eval,
    local_rows,
    exact_quot,
    certify_branches_strict,
    verify_nakayama_layer,
    image_rank,
    eval_poly_in_u,
    translate_ser,
    invariants_ser,
    th_ser,
    run_f22_negative_selftest,
)

OUT = HERE / "certs" / "push3_stream2_cert.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def reduced_cubic_tag(KL, rho, o_bar, w_bar, is_P, binf):
    """Canonical tag string of the reduced cubic (ell * F / pi) / X(z) mod m_v."""
    RX = fq_default_poly_ctx(KL)
    z = RX([KL(0), KL(1)])
    Pz = RX([KL(25), KL(6), KL(1)])
    Qz = RX([KL(25), KL(P - 6), KL(1)])
    W = Pz * Qz * RX([KL(25), KL(P - 1)])
    if is_P:
        Qp = rho * rho - KL(6) * rho + KL(25)
        dPp = KL(2) * rho + KL(6)
        dQp = KL(2) * rho - KL(6)
        dQz = RX([KL(P - 6), KL(2)])
        c0_pi = Qp * (rho * W + (rho - KL(25)) * z * Pz * Qz)
        cs_mod = -(rho - KL(25)) * Qp * rho * dPp * W
        ct_pi = (rho - KL(25)) * (Qp * z * Pz * dQz * RX([KL(25), KL(P - 1)]) - rho * dQp * W)
        q5 = (w_bar * cs_mod + ct_pi) if binf else (c0_pi + w_bar * cs_mod + o_bar * ct_pi)
        nat_poly, opp_poly = Pz, Qz
        rhobar = KL(P - 6) - rho
    else:
        Pp = rho * rho + KL(6) * rho + KL(25)
        dQp = KL(2) * rho - KL(6)
        dPp = KL(2) * rho + KL(6)
        dPz = RX([KL(6), KL(2)])
        c0_pi = Pp * (rho * W + (rho - KL(25)) * z * Pz * Qz)
        ct_mod = -(rho - KL(25)) * Pp * rho * dQp * W
        cs_pi = (rho - KL(25)) * (Pp * z * dPz * Qz * RX([KL(25), KL(P - 1)]) - rho * dPp * W)
        q5 = (w_bar * ct_mod + cs_pi) if binf else (c0_pi + w_bar * ct_mod + o_bar * cs_pi)
        nat_poly, opp_poly = Qz, Pz
        rhobar = KL(6) - rho
    assert not q5.is_zero()
    cub, rem = divmod(q5, nat_poly)
    assert rem.is_zero()
    tags = []
    if cub.degree() < 3:
        tags.append(("inf", 3 - cub.degree(), 1))
    for fac, m in cub.factor()[1]:
        if fac.degree() == 1:
            x = -fac[0] / fac[1]
            if x.is_zero():
                tg = "0"
            elif x == KL(25):
                tg = "25"
            elif x == rho:
                tg = "R(rho)"
            elif x == rhobar:
                tg = "rhobar"
            elif opp_poly(x).is_zero():
                tg = "oppPQ"
            else:
                tg = "reg"
            tags.append((tg, m, 1))
        else:
            tg = "oppPQ" if fac.gcd(opp_poly).degree() > 0 else "reg"
            tags.append((tg, m, fac.degree()))
    tags.sort()
    return " ".join(f"{a}^{m}" + (f"(d{d})" if d > 1 else "") for a, m, d in tags)


def verify_ferrari_cubic_zero(ft, tp, k):
    """Verify F_fer(tp) == 0 mod s^k for the rescaled quartic ft and rescaled Ferrari root tp."""
    f0, f1, f2, f3, f4 = ft
    tp2 = tp.mul_low(tp, k)
    tp3 = tp2.mul_low(tp, k)
    c1 = (f1.mul_low(f3, k) - 4 * f4.mul_low(f0, k)).truncate(k)
    c0 = (f1.mul_low(f1, k).mul_low(f4, k) + f3.mul_low(f3, k).mul_low(f0, k) - 4 * f4.mul_low(f2, k).mul_low(f0, k)).truncate(k)
    res = (tp3 - f2.mul_low(tp2, k) + c1.mul_low(tp, k) - c0).truncate(k)
    assert res.is_zero(), f"Ferrari cubic residual nonzero on branch (ord={order(res)} < {k})"


def certify_target_centre(tag, h, idx, is_P, binf, p2_r):
    t_c = time.time()
    n = max(256, p2_r["n_used"])
    rule = p2_r["rule"]
    assert rule in ("PQ-inf", "PQ-b0")

    while True:
        _, data, cs = enumerate_centres(h, n)
        c = cs[idx]
        F2 = c["F2"]
        assert (c["kind"] == "binf") == binf
        if not binf:
            assert c["beta"].is_zero()
        rows = local_rows(data, c, n)
        E, NT, NS, D = rows
        dE = [j * E[j] for j in range(1, len(E))]
        try:
            brs, n_cert, H_list = certify_branches_strict(E, F2, c["mu"], min_n=n, max_n=n)
            cuts = [H - br["q_tot"] + 1 for br, H in zip(brs, H_list)]
            fields = [br["F"] for br in brs]
            br_data = []
            cub_set = set()
            for br, H, cut in zip(brs, H_list, cuts):
                F = br["F"]
                rx, K = F.RX, F.K
                u, y, e = br["u_s"], br["y_s"], br["q_tot"]
                Hp = branch_eval(dE, br, n)
                avail = n - H
                den = Hp.mul_low(branch_eval([D], br, n), avail)
                hd = order(den)
                if hd is None or avail <= hd:
                    raise NeedMore
                k = avail - hd
                if k < cut + 2 * e:
                    raise NeedMore
                T, kT = exact_quot(branch_eval(NT, br, n).truncate(avail), den, avail)
                S_tau, kS = exact_quot(branch_eval(NS, br, n).truncate(avail), den, avail)
                if min(kT, kS) < cut:
                    raise NeedMore
                r0 = br["emb"](c["r0"])
                s6 = K(6) if is_P else K(P - 6)
                rb = (-s6) - r0
                pi_s = u.mul_low(rx([K(2) * r0 + s6]) + u, k).truncate(k)
                if not binf:
                    b_s = rx([br["emb"](c["beta"])]) + y
                    V_s = (b_s - T).truncate(k) if is_P else T.truncate(k)
                    o_s = T.truncate(k) if is_P else (b_s - T).truncate(k)
                else:
                    b_s = None
                    V_s = (rx([K(1)]) - T).truncate(k) if is_P else T.truncate(k)
                    o_s = T.truncate(k) if is_P else (rx([K(1)]) - T).truncate(k)

                w_s, kw = exact_quot(V_s, pi_s, k)
                tau_pi, kt = exact_quot(S_tau, pi_s, k)
                k_min = min(kw, kt)
                if k_min < cut:
                    raise NeedMore
                w_bar = w_s[0] if order(w_s) == 0 else K(0)
                o_bar = o_s[0] if order(o_s) == 0 else K(0)
                cub_set.add(reduced_cubic_tag(K, r0, o_bar, w_bar, is_P, binf))

                ft = []
                for A, Bc, Cc in TRIP:
                    A_s = eval_poly_in_u(K, rx, A, r0, u, e, k)
                    B_s = eval_poly_in_u(K, rx, Bc, r0, u, e, k)
                    C_s = eval_poly_in_u(K, rx, Cc, r0, u, e, k)
                    fi = (A_s.mul_low(y, k) + B_s + C_s.mul_low(T, k)).truncate(k) if binf else (A_s + B_s.mul_low(b_s, k) + C_s.mul_low(T, k)).truncate(k)
                    fti, kf = exact_quot(fi, pi_s, k)
                    ft.append(fti)
                    k_min = min(k_min, kf)
                if k_min < cut:
                    raise NeedMore
                ft = [el.truncate(k_min) for el in ft]
                tau_pi = tau_pi.truncate(k_min)
                w_s = w_s.truncate(k_min)
                pi_s = pi_s.truncate(k_min)
                V_s = V_s.truncate(k_min)
                o_s = o_s.truncate(k_min)
                y_t = y.truncate(k_min)

                # Verify exact Ferrari cubic F_fer(tau_pi) == 0 mod s^{k_min} on every branch!
                verify_ferrari_cubic_zero(ft, tau_pi, k_min)

                br_data.append((br, H, hd, cut, rx, K, u, y_t, pi_s, V_s, o_s, w_s, tau_pi, ft, T, S_tau, r0, rb, k_min))

            # Verify cubic configs match Push-2 exactly
            assert sorted(cub_set) == p2_r["cubic_configs"], (sorted(cub_set), p2_r["cubic_configs"])

            # Build Push-2 AND Push-3 Stream 2 generators on every branch
            p2_by_name = {}
            p3_by_name = {}
            p3_orders = {}
            p3_min_surplus = {}

            for tup in br_data:
                br, H, hd, cut, rx, K, u, y_t, pi_s, V_s, o_s, w_s, tau_pi, ft, T, S_tau, r0, rb, k_min = tup
                if rule == "PQ-inf":
                    g_p2 = {
                        "1/(b*pi)": exact_quot(y_t, pi_s, k_min),
                        "V=(V/b)*b": exact_quot(V_s, y_t, k_min),
                        "1/V": exact_quot(y_t, V_s, k_min),
                    }
                    g_p3 = {
                        "pi/w": exact_quot(pi_s, w_s, k_min),
                    }
                else:
                    g_p2 = {
                        "o/pi": exact_quot(o_s, pi_s, k_min),
                        "b/pi": exact_quot(y_t, pi_s, k_min),
                        "o/V": exact_quot(o_s, V_s, k_min),
                        "V/o": exact_quot(V_s, o_s, k_min),
                        "b/V": exact_quot(y_t, V_s, k_min),
                    }
                    gR, tcR = translate_ser(rx, K, ft, tau_pi, rx([r0]) + u.truncate(k_min), k_min)
                    grb, tcrb = translate_ser(rx, K, ft, tau_pi, rx([rb]), k_min)
                    Fd, Dc, I, J, tb, S = invariants_ser(rx, K, ft, tau_pi, k_min)
                    thR_n, thR_d = th_ser(rx, K, gR, tcR, k_min)
                    g_p3 = {
                        "pi*thR": exact_quot(pi_s.mul_low(thR_n, k_min), thR_d, k_min),
                        "Dc/(pi+Dc^2)": exact_quot(Dc, (pi_s + Dc.mul_low(Dc, k_min)).truncate(k_min), k_min),
                        "grb1/(Fd+grb1^2)": exact_quot(grb[1], (Fd + grb[1].mul_low(grb[1], k_min)).truncate(k_min), k_min),
                    }

                for nm, (el, kel) in g_p2.items():
                    if kel < cut:
                        raise NeedMore(f"{rule} p2 {nm}: {kel} < {cut}")
                    p2_by_name.setdefault(nm, []).append(el.truncate(cut))
                for nm, (el, kel) in g_p3.items():
                    if kel < cut:
                        raise NeedMore(f"{rule} p3 {nm}: {kel} < {cut}")
                    ov = order(el)
                    p3_orders.setdefault(nm, []).append(str(ov) if ov is not None else f">={kel}")
                    surplus = kel - cut
                    p3_min_surplus[nm] = min(p3_min_surplus.get(nm, surplus), surplus)
                    p3_by_name.setdefault(nm, []).append(el.truncate(cut))
            break
        except NeedMore:
            n *= 2
            if n > 2048:
                raise RuntimeError(f"Precision > 2048 at {tag} #{idx}")
        except RuntimeError as ex:
            if "Strict branch certification failed" in str(ex):
                n *= 2
                if n > 2048:
                    raise
            else:
                raise

    # Strict Nakayama layer check
    delta_tot = p2_r["delta_tot"]
    dim_A, total_dim, dim_A_plus = verify_nakayama_layer(brs, H_list, F2, c["mu"], delta_tot)
    delta_pt = delta_tot // F2.deg
    assert delta_pt == p2_r["delta_pt"]
    assert len(brs) == p2_r["n_branches"] and max(H_list) == p2_r["max_H"]

    g_u = [d[6].truncate(d[3]) for d in br_data]
    g_y = [d[7].truncate(d[3]) for d in br_data]
    g_T = [d[14].truncate(d[3]) for d in br_data]
    g_S = [d[15].truncate(d[3]) for d in br_data]
    g_w = [d[11].truncate(d[3]) for d in br_data]
    g_tp = [d[12].truncate(d[3]) for d in br_data]

    # Exact baseline, Push-1, Push-2, and Push-3 image_rank verification
    dim_base, _ = image_rank(cuts, fields, brs, [g_u, g_y, g_T, g_S], F2)
    base_tot = dim_base - dim_A
    assert base_tot == p2_r["base_tot"]
    base_pt = base_tot // F2.deg

    dim_pq1, _ = image_rank(cuts, fields, brs, [g_u, g_y, g_T, g_S, g_w, g_tp], F2)
    pq1_tot = dim_pq1 - dim_A
    assert pq1_tot == p2_r["pq1_tot"]
    pq1_pt = pq1_tot // F2.deg

    p2_gens = [g_u, g_y, g_T, g_S, g_w, g_tp] + list(p2_by_name.values())
    dim_pq2, _ = image_rank(cuts, fields, brs, p2_gens, F2)
    pq2_tot = dim_pq2 - dim_A
    assert pq2_tot == p2_r["pq2_tot"], (tag, idx, pq2_tot, p2_r["pq2_tot"])
    pq2_pt = pq2_tot // F2.deg

    p3_gens = p2_gens + list(p3_by_name.values())
    dim_pq3, _ = image_rank(cuts, fields, brs, p3_gens, F2)
    pq3_tot = dim_pq3 - dim_A
    assert pq3_tot % F2.deg == 0
    pq3_pt = pq3_tot // F2.deg
    new_over_p2 = pq3_tot - pq2_tot
    open_after = delta_tot - pq3_tot
    assert open_after == 0, f"Expected full closure at {tag} #{idx}, got open={open_after}"

    elapsed = round(time.time() - t_c, 2)
    print(
        f"  {tag} #{idx:2d} [{rule:6s}] geo={F2.deg} mu={c['mu']} n={n} d={delta_pt} | "
        f"base={base_pt} pq1={pq1_pt} pq2={pq2_pt} -> pq3={pq3_pt}/{delta_pt} "
        f"(+{new_over_p2} over Push-2, open={open_after}) [{elapsed}s]",
        flush=True,
    )
    return {
        "place": tag,
        "h": h,
        "idx": idx,
        "rule": rule,
        "kind": c["kind"],
        "d_res": c["d_res"],
        "geo": F2.deg,
        "mu": c["mu"],
        "n_used": n,
        "beta": "inf" if binf else str(c["beta"]),
        "cubic_configs": sorted(cub_set),
        "n_branches": len(brs),
        "max_H": max(H_list),
        "ferrari_cubic_verified_all_branches": True,
        "nakayama_layer_passed": True,
        "dim_A": dim_A,
        "total_dim": total_dim,
        "dim_A_plus": dim_A_plus,
        "delta_pt": delta_pt,
        "delta_tot": delta_tot,
        "base_pt": base_pt,
        "base_tot": base_tot,
        "pq1_pt": pq1_pt,
        "pq1_tot": pq1_tot,
        "pq2_pt": pq2_pt,
        "pq2_tot": pq2_tot,
        "pq3_pt": pq3_pt,
        "pq3_tot": pq3_tot,
        "new_over_push2": new_over_p2,
        "open_after": open_after,
        "push2_generators": list(p2_by_name.keys()),
        "push3_new_generators": list(p3_by_name.keys()),
        "push3_branch_orders": p3_orders,
        "push3_min_prec_surplus": p3_min_surplus,
        "elapsed_sec": elapsed,
    }


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    p2_cert = json.load(open(PUSH2 / "certs" / "push2_pq_dvr_cert.json"))
    p2_by_key = {
        (pl["place"], r["idx"]): r
        for pl in p2_cert["places"]
        for r in pl["centres"]
    }

    targets = [
        ("P=0", [25, 6, 1], 28, True, True),
        ("Q=0", [25, P - 6, 1], 28, False, True),
        ("P=0", [25, 6, 1], 24, True, False),
        ("Q=0", [25, P - 6, 1], 22, False, False),
    ]

    recs = []
    by_rule = {}
    tot_open_before = tot_new = tot_open_after = 0
    for tag, h, idx, is_P, binf in targets:
        p2_r = p2_by_key[(tag, idx)]
        rec = certify_target_centre(tag, h, idx, is_P, binf, p2_r)
        recs.append(rec)
        ob = rec["delta_tot"] - rec["pq2_tot"]
        nw = rec["new_over_push2"]
        oa = rec["open_after"]
        tot_open_before += ob
        tot_new += nw
        tot_open_after += oa
        rs = by_rule.setdefault(rec["rule"], {"centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0})
        rs["centres"] += 1
        rs["open_before"] += ob
        rs["new_over_push2"] += nw
        rs["open_after"] += oa

    assert tot_open_before == 24 and tot_new == 24 and tot_open_after == 0
    assert by_rule["PQ-inf"] == {"centres": 2, "open_before": 4, "new_over_push2": 4, "open_after": 0}
    assert by_rule["PQ-b0"] == {"centres": 2, "open_before": 20, "new_over_push2": 20, "open_after": 0}

    cert = {
        "task": "Paper 4 Exact Genus Push-3 Stream 2 — Complete Closure of PQ-inf (4/4) and PQ-b0 (20/20)",
        "prime": P,
        "f22_negative_selftest_passed": True,
        "stream2_open_before_push3": tot_open_before,
        "stream2_new_over_push2": tot_new,
        "stream2_open_after_push3": tot_open_after,
        "by_rule": by_rule,
        "centres": recs,
        "elapsed_sec": round(time.time() - t0, 2),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(
        f"\nDONE ({cert['elapsed_sec']}s): Stream 2 CLOSED {tot_new}/{tot_open_before} units "
        f"(PQ-inf: +4/4, PQ-b0: +20/20, open={tot_open_after}). Wrote {OUT}",
        flush=True,
    )


if __name__ == "__main__":
    main()
