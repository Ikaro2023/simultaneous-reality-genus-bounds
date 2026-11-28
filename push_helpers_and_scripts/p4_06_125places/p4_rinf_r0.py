"""Complete arithmetic resolution of the fibres R = inf (69 units) and R = 0 (69 units).

Inputs proved elsewhere:  Lemma T at R = inf and R = 0 (p4_lemmas.certify_regimes) => t integral
(and s^4 tau_sigma resp. tau_sigma integral via the monic Ferrari cubic).
 * mu = 8 centre: triple pole cluster, Lemma 3.3(b)  (p4_triple.run_centre).
 * mu = 2 nodes (rule RC): reduced quintic  'inf^2 + 3 regular simple'  (R = inf), resp.
   '0^2 + 3 regular simple' (R = 0): a double pole cluster {R, z1} at z = inf (resp. 0), gamma = -1/2.
   z1 must be paired with a regular root (integral jet by L1), so h(z1) is integral; by (L4)
   the extreme coefficients of q_{-1/2} (-9/2 and 1/2) are units, forcing v(1/z1) = v(s)
   (resp. v(z1) = v(R)).  Hence s*f3/zeta = -s*sum z_i (resp. R*f1/f0 = -R*sum 1/z_i) is integral.
"""
import sys, json
sys.dont_write_bytecode = True
from p4_places import *
from p4_triple import run_centre, coeff_triplets, el_of_f
from p4_stage2 import config
from p4_inspect import reduced_quintic, branch_values, branch_orders


def run_place(h):
    name = "R=inf" if h is None else "R=0"
    prec = min(WID, 138 + 260)
    F, data, cs = enumerate_centres(h, prec)
    trip = coeff_triplets(h is None)
    recs, total, gain = [], 0, 0
    for c in cs:
        geo = F.deg * c["d_res"]
        if c["mu"] == 8:
            r = run_centre(name, h, 785672 if h is None else 642859, None if h is None else 0)
            g = r["gains_per_point"]["base + Lemma3.3(b) generators"]
            assert g == r["delta"] == 40
            recs.append({"centre": "triple pole cluster b0=%d" % r["b0"], "mu": 8, "delta": 40, "geom_points": geo,
                         "gain": g, "base_gain": r["gains_per_point"]["base [t, tau]"], "detail": r})
            total += geo * 40
            gain += geo * g
            continue
        assert c["mu"] == 2
        F2 = c["F2"]
        tr = lambda rr: F2.RX(c["emb_p"](rr).coeffs()[:prec])
        d0c, br, D = centre_delta(F2, taylor_y([tr(rr) for rr in data[0]], c["beta"]), 2, prec)
        assert d0c == 1
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, 90)
        te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, 6)
        confs = set()
        for brr, FL, val, o in branch_values(E_sh, F2, 2, Nt_sh, [Eb_sh, [d0]], 16):
            assert val is not None and o >= 0
            KL = FL.K
            r0 = None if c["r0"] is None else brr["emb"](c["r0"])
            tg = config(KL, reduced_quintic(KL, r0, brr["emb"](c["beta"]), val), r0)
            pole = "inf" if h is None else "0"
            assert [x for x in tg if x[0] != "reg"] == [(pole, 2, 1)] and sum(d for tg_, m, d in tg if tg_ == "reg" and m == 1) == 3, tg
            confs.add(" ".join(f"{a}^{m}" + (f"(d{d})" if d > 1 else "") for a, m, d in tg))
        fe = [el_of_f(C, tp, c["beta"], te) for tp in trip]
        u = C.u_pow(1)
        g_el = C.mul(u, C.div(fe[3], fe[4], 8)) if h is None else C.mul(u, C.div(fe[1], fe[0], 8))
        bo = branch_orders(C, g_el, E_sh, 2, 30)
        assert all(o is None or o >= 0 for o in bo)
        base = span_gain(C, [te, se], 1, 4)
        g = span_gain(C, [te, se, g_el], 1, 4)
        assert g == 1
        recs.append({"centre": "node d_res=%d" % c["d_res"], "mu": 2, "delta": 1, "geom_points": geo, "gain": g,
                     "base_gain": base, "configs": sorted(confs), "generator": "s*f3/zeta" if h is None else "R*f1/f0"})
        total += geo
        gain += geo * g
    assert total == 69 and gain == 69
    return {"place": name, "delta": total, "gain": gain, "centres": recs}


if __name__ == "__main__":
    out = [run_place(None), run_place([0, 1])]
    json.dump(out, open("rinf_r0_cert.json", "w"), indent=1, sort_keys=True)
    for r in out:
        print(r["place"], r["delta"], r["gain"], [(x["centre"], x["geom_points"], x["base_gain"], x["gain"]) for x in r["centres"]])
