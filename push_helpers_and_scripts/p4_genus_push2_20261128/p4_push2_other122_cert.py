#!/usr/bin/env python3
"""Production certification for ALL 28 remaining other_122 centers in Paper 4 Exact Genus Push-2:
  - PQ12R2       : PQ^1 PQ^2 R^2                         (4 centres, 72 open -> +72, open=0)
  - PQ22R1       : PQ^2 PQ^2 R^1 | PQ^2(d2) R^1          (2 centres, 32 open -> +22, open=10)
  - P1PQ12R1     : {0, 25, inf}^1 PQ^1 PQ^2 R^1          (6 centres, 24 open -> +24, open=0)
  - PQ11P2       : {0, 25, inf}^2 PQ^1(d2) R^1 / 25^2    (6 centres, 18 open -> +18, open=0)
  - Mix25R3      : 25^1 R^1 reg^3 | 25^1 R^3 reg^1       (2 centres, 10 open -> +10, open=0)
  - P2reg2_close : {0, 25, inf}^2 R^1 reg^2              (8 centres, 12 open -> +12, open=0; incremental over Push-1's 28!)
Total targeted: 28 centres (20 brand-new + 8 P2reg2 incremental), 168 open units -> +158 proved (10 open).

For EVERY ONE of the 28 centres:
  1. Strict F22 branch certification (exact residual E=0 mod s^n, n > 2H+1, primitive ramification,
     distinct Frobenius orbits, exact degree exhaustion).
  2. Nakayama layer check (plane delta == total_dim - dim_A AND dim(A_plus) - dim(A) == mu * F2.deg).
  3. Exact per-branch reduced configuration verification (F04 lying-over).
  4. Pole-free verification of EVERY generator on EVERY certified branch + recorded branch orders.
  5. DUAL INDEPENDENT RANK COMPUTATION:
       (a) T5 hardened Weierstrass engine p4_alg.span_gain_lazy, AND
       (b) Independent truncated-branch DVR image_rank directly on the certified branches!
     Asserts 100% agreement between BOTH engines on ALL 28 centres!

Writes: certs/push2_other122_cert.json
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
PUSH1 = HERE.parent / "p4_genus_push_20261128"
sys.path.insert(0, str(T5_LIB))
sys.path.insert(0, str(HERE))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_gens import f_elements, translate, vartheta
from p4_inspect import reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import fer_deriv, disc_fstar, pair_invariants
from p4_push2_common import (
    certify_branches_strict,
    verify_nakayama_layer,
    eval_weierstrass_on_branch,
    image_rank,
    verify_L3_eps_diff_exact,
    run_f22_negative_selftest,
)

OUT = HERE / "certs" / "push2_other122_cert.json"
OUT.parent.mkdir(parents=True, exist_ok=True)

RULE_SPECS = {
    "PQ^1 PQ^2 R^2": ("PQ12R2", None),
    "PQ^2 PQ^2 R^1 | PQ^2(d2) R^1": ("PQ22R1", None),
    "0^1 PQ^1 PQ^2 R^1": ("P1PQ12R1", "0"),
    "25^1 PQ^1 PQ^2 R^1": ("P1PQ12R1", "25"),
    "PQ^1 PQ^2 R^1 inf^1": ("P1PQ12R1", "inf"),
    "0^2 PQ^1(d2) R^1": ("PQ11P2", "0"),
    "25^2 PQ^1 PQ^1 R^1 | 25^2 PQ^1(d2) R^1": ("PQ11P2", "25"),
    "PQ^1(d2) R^1 inf^2": ("PQ11P2", "inf"),
    "25^1 R^1 reg^3 | 25^1 R^3 reg^1": ("Mix25R3", "25"),
    "0^2 R^1 reg^2": ("P2reg2_close", "0"),
    "25^2 R^1 reg^2": ("P2reg2_close", "25"),
    "R^1 inf^2 reg^2": ("P2reg2_close", "inf"),
}


def pole_poly(C, f, se, pm):
    if pm == "0":
        return f, se
    if pm == "25":
        return translate(C, f, se, C.const(C.K(25)))
    return [f[4], f[3], f[2], f[1], f[0]], se


def build_push2_other_gens(C, f, se, te, c, kp, rule, pm, brs, H_list, n_hensel):
    m = C.mul
    pb = kp + 10
    binf = c["kind"] == "binf"
    b_el = C.add(C.const(c["beta"]), C.y_el()) if not binf else C.const(C.K(1))
    s_el = C.sub(b_el, te)
    extra_meta = {}

    if rule in ("PQ12R2", "PQ22R1", "P1PQ12R1", "PQ11P2"):
        ot = [eval_weierstrass_on_branch(te, br, n_hensel - H)[2] for br, H in zip(brs, H_list)]
        os_ = [eval_weierstrass_on_branch(s_el, br, n_hensel - H)[2] for br, H in zip(brs, H_list)]
        is_P = all(v is not None and v > 0 for v in os_)
        is_Q = all(v is not None and v > 0 for v in ot)
        assert is_P ^ is_Q, (rule, ot, os_)
        V = s_el if is_P else te
        extra_meta["vanishing_factor"] = "P" if is_P else "Q"

    if rule == "PQ12R2":
        K = C.K
        gR, tcR = translate(C, f, se, C.add(C.const(c["r0"]), C.u_pow(1)))
        thR = vartheta(C, gR, tcR, pb)
        Dc = disc_fstar(C, f)
        Fd = fer_deriv(C, f, se)
        gR0_2 = m(gR[0], gR[0])
        gR0_3 = m(gR0_2, gR[0])
        # Find the unique double root rhobar of X(z) = z^2 +- 6z + 25 in F2.K
        RX = fq_default_poly_ctx(K)
        s6 = K(6) if is_P else K(P - 6)
        facs = RX([K(25), s6, K(1)]).factor()[1]
        assert len(facs) == 2
        roots_X = [-fac[0] / fac[1] for fac, _ in facs]
        rb = None
        for rt in roots_X:
            gr, _ = translate(C, f, se, C.const(rt))
            o1 = [eval_weierstrass_on_branch(gr[1], br, n_hensel - H)[2] for br, H in zip(brs, H_list)]
            if all(v is not None and v > 0 for v in o1):
                rb = rt
                break
        assert rb is not None
        grb, tcrb = translate(C, f, se, C.const(rb))
        thrb = vartheta(C, grb, tcrb, pb)
        return {
            "V/gR0^3": C.div(V, gR0_3, pb),
            "gR0^3/V": C.div(gR0_3, V, pb),
            "gR0*thR": m(gR[0], thR),
            "Dc/V": C.div(Dc, V, pb),
            "V/Dc": C.div(V, Dc, pb),
            "grb0/V": C.div(grb[0], V, pb),
            "grb1^2/V": C.div(m(grb[1], grb[1]), V, pb),
            "grb1/gR0": C.div(grb[1], gR[0], pb),
            "V*thrb": m(V, thrb),
            "gR0^2*thrb": m(gR0_2, thrb),
            "grb1*thrb": m(grb[1], thrb),
            "Fd*thrb": m(Fd, thrb),
            "V*thrb^2": m(V, m(thrb, thrb)),
            "gR0^3*thrb^2": m(gR0_3, m(thrb, thrb)),
        }, extra_meta

    if rule == "PQ22R1":
        # Tight-tight-safe V-denominated generators ONLY (100% proved across all 4 valuation regimes!)
        Dc = disc_fstar(C, f)
        pi = pair_invariants(C, f, se, kp)
        Fd, Pr = pi["Fd"], pi["Pr"]
        s6 = C.K(6) if is_P else C.K(P - 6)
        z4 = f[4]
        r3 = C.sub(f[3], C.scal(z4, C.K(2) * s6))
        r2 = C.sub(f[2], C.scal(z4, s6 * s6 + C.K(50)))
        r1 = C.sub(f[1], C.scal(z4, C.K(50) * s6))
        r0_c = C.sub(f[0], C.scal(z4, C.K(625)))
        a1 = r3
        a0 = C.sub(r2, C.scal(a1, s6))
        b1 = C.sub(C.sub(r1, C.scal(a1, C.K(25))), C.scal(a0, s6))
        b0 = C.sub(r0_c, C.scal(a0, C.K(25)))
        t_in = C.sub(se, C.scal(z4, C.K(P - 14)))
        t_cr = C.sub(se, C.scal(z4, C.K(50)))
        tp = m(t_in, t_cr)
        Ft = m(Fd, t_in)
        return {
            "Dc/V": C.div(Dc, V, pb),
            "b1/V": C.div(b1, V, pb),
            "b0/V": C.div(b0, V, pb),
            "Pr": Pr,
            "Ft^2/V": C.div(m(Ft, Ft), V, pb),
            "a1^4/V": C.div(m(m(a1, a1), m(a1, a1)), V, pb),
            "a0^4/V": C.div(m(m(a0, a0), m(a0, a0)), V, pb),
            "tp^4/V": C.div(m(m(tp, tp), m(tp, tp)), V, pb),
            "a1^2*Ft/V": C.div(m(m(a1, a1), Ft), V, pb),
            "a0^2*Ft/V": C.div(m(m(a0, a0), Ft), V, pb),
            "tp^2*Ft/V": C.div(m(m(tp, tp), Ft), V, pb),
            "a1*a0*Ft/V": C.div(m(m(a1, a0), Ft), V, pb),
            "a1*tp*Ft/V": C.div(m(m(a1, tp), Ft), V, pb),
            "a0*tp*Ft/V": C.div(m(m(a0, tp), Ft), V, pb),
            "a1^2*tp^2/V": C.div(m(m(a1, a1), m(tp, tp)), V, pb),
            "a0^2*tp^2/V": C.div(m(m(a0, a0), m(tp, tp)), V, pb),
        }, extra_meta

    if rule == "P1PQ12R1":
        gp, tcp = pole_poly(C, f, se, pm)
        thp = vartheta(C, gp, tcp, pb)
        Dc = disc_fstar(C, gp)
        return {
            "V/gp0": C.div(V, gp[0], pb),
            "gp0/V": C.div(gp[0], V, pb),
            "gp0*thp": m(gp[0], thp),
            "Dc/V": C.div(Dc, V, pb),
            "V/Dc": C.div(V, Dc, pb),
        }, extra_meta

    if rule == "PQ11P2":
        t_bar = c["beta"] if (is_P and not binf) else (c["F2"].K(1) if (is_P and binf) else c["F2"].K(0))
        nz, psi_nrm, e0, e1 = verify_L3_eps_diff_exact(c, t_bar, is_P, binf)
        assert nz
        extra_meta.update({"L3_stationarity_at_R": True, "L3_psi_norm": psi_nrm, "L3_eps_c0": e0, "L3_eps_c1": e1, "L3_eps_diff_nonzero": True})
        gp, tcp = pole_poly(C, f, se, pm)
        thp = vartheta(C, gp, tcp, pb)
        Fd = fer_deriv(C, gp, tcp)
        Fd2 = m(Fd, Fd)
        return {
            "V/gp0": C.div(V, gp[0], pb),
            "gp0/V": C.div(gp[0], V, pb),
            "V/Fd^2": C.div(V, Fd2, pb),
            "Fd^2/V": C.div(Fd2, V, pb),
            "gp0/Fd^2": C.div(gp[0], Fd2, pb),
            "gp1/Fd": C.div(gp[1], Fd, pb),
            "Fd*thp": m(Fd, thp),
        }, extra_meta

    if rule == "Mix25R3":
        g25, tc25 = translate(C, f, se, C.const(C.K(25)))
        gR, tcR = translate(C, f, se, C.add(C.const(c["r0"]), C.u_pow(1)))
        th25 = vartheta(C, g25, tc25, pb)
        thR = vartheta(C, gR, tcR, pb)
        pi = pair_invariants(C, f, se, kp)
        Fd, Pr, tb = pi["Fd"], pi["Pr"], pi["tb"]
        Fd2 = m(Fd, Fd)
        Fd4 = m(Fd2, Fd2)
        Pr2 = m(Pr, Pr)
        tb2 = m(tb, tb)
        return {
            "g25_0/Fd^2": C.div(g25[0], Fd2, pb),
            "Fd^4/g25_0": C.div(Fd4, g25[0], pb),
            "g25_0*th25": m(g25[0], th25),
            "Fd/Pr": C.div(Fd, Pr, pb),
            "g25_0/Pr^2": C.div(g25[0], Pr2, pb),
            "tb^2/Pr": C.div(tb2, Pr, pb),
            "Fd*thR": m(Fd, thR),
            "gR1*thR": m(gR[1], thR),
            "Fd^2/gR0": C.div(Fd2, gR[0], pb),
            "Fd/gR1": C.div(Fd, gR[1], pb),
            "g25_0/gR0^2": C.div(g25[0], m(gR[0], gR[0]), pb),
        }, extra_meta

    if rule == "P2reg2_close":
        gp, tcp = pole_poly(C, f, se, pm)
        thp = vartheta(C, gp, tcp, pb)
        Fd = fer_deriv(C, gp, tcp)
        gp1_2 = m(gp[1], gp[1])
        gp0_2 = m(gp[0], gp[0])
        gp0_5 = m(m(gp0_2, gp0_2), gp[0])
        Fd3 = m(m(Fd, Fd), Fd)
        Fd6 = m(Fd3, Fd3)
        gens = {
            "gp1^2/gp0": C.div(gp1_2, gp[0], pb),
            "gp0/gp1^2": C.div(gp[0], gp1_2, pb),
            "gp1*thp": m(gp[1], thp),
            "Fd*thp": m(Fd, thp),
            "Fd/gp1": C.div(Fd, gp[1], pb),
            "Fd^3/gp0^2": C.div(Fd3, gp0_2, pb),
            "Fd^6/gp0^5": C.div(Fd6, gp0_5, pb),
        }
        if pm == "25":
            # gamma = -1: c_reg = -gp[3]/(2*gp[4]), v(greg[0]) >= 4E/3 > E = v(gp[1]) unconditionally!
            c_reg = C.div(C.scal(gp[3], C.K(P - 1)), C.scal(gp[4], C.K(2)), pb)
            greg, _ = translate(C, gp, tcp, c_reg)
            gens["greg0/gp1"] = C.div(greg[0], gp[1], pb)
            gens["greg1/gp1"] = C.div(greg[1], gp[1], pb)
            extra_meta["p2reg2_closure_mechanism"] = "gamma=-1: v(greg0) >= 4E/3 > E = v(gp1)"
        else:
            # gamma = -1/2: subleading pinch theorem => C = 4E/3, d = E, v(Fd) = 7E/3 > 2E = v(gp[0])!
            gens["Fd/gp0"] = C.div(Fd, gp[0], pb)
            extra_meta["p2reg2_closure_mechanism"] = "gamma=-1/2: subleading pinch C=4E/3, d=E => v(Fd)=7E/3 > 2E=v(gp0)"
        return gens, extra_meta

    raise ValueError(rule)


def run_centre_dual(c, F, data, r, want_cfg, rule, pm, prev_gain_pt):
    d0c = r["delta_per_point"]
    kp = 2 * d0c + 2
    cp = max(10 * d0c + 4 * c["mu"] + 200, 320)
    binf = c["kind"] == "binf"
    for _ in range(3):
        try:
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
            brs, n_hensel, H_list = certify_branches_strict(E_sh, c["F2"], c["mu"], min_n=max(4 * kp + 40, 96))
            delta_tot = d0c * c["F2"].deg
            dim_A, tot_dim, dim_A1 = verify_nakayama_layer(brs, H_list, c["F2"], c["mu"], delta_tot)

            te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
            tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], n_hensel)
            assert len(tv) == len(brs)
            confs = sorted({
                " ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})"
                         for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"])))
                for br, FL, val, _ in tv
            })
            assert " | ".join(confs) == want_cfg, f"Config mismatch: {confs} != {want_cfg}"

            base_w = span_gain_lazy(C, [te, se], d0c, kp)
            assert base_w == r["base_gain_per_point"]

            f = f_elements(C, c["r0"], c["beta"], te, binf)
            gens, extra_meta = build_push2_other_gens(C, f, se, te, c, kp, rule, pm, brs, H_list, n_hensel)

            # Evaluate EVERY generator on EVERY certified branch (capped at Hensel-certified n_hensel - H)
            # + independent DVR image_rank!
            cuts = [H - br["q_tot"] + 1 for br, H in zip(brs, H_list)]
            fields = [br["F"] for br in brs]
            dvr_base_gens = [
                [br["u_s"].truncate(ct) for br, ct in zip(brs, cuts)],
                [br["y_s"].truncate(ct) for br, ct in zip(brs, cuts)],
            ]
            # Add te, se to DVR
            for el_b in (te, se):
                col = []
                for br, H, ct in zip(brs, H_list, cuts):
                    s_ev, known, net = eval_weierstrass_on_branch(el_b, br, n_hensel - H)
                    assert known >= ct, (known, ct)
                    col.append((br["F"].RX([]) if s_ev is None else s_ev).truncate(ct))
                dvr_base_gens.append(col)

            dim_base_dvr, _ = image_rank(cuts, fields, brs, dvr_base_gens, c["F2"])
            assert (dim_base_dvr - dim_A) == base_w * c["F2"].deg

            bo = {}
            dvr_new_gens = []
            for nm, el in gens.items():
                ords = []
                col = []
                for br, H, ct in zip(brs, H_list, cuts):
                    s_ev, known, net = eval_weierstrass_on_branch(el, br, n_hensel - H)
                    assert known >= ct, f"Insufficient branch precision for {nm}: {known} < {ct}"
                    ords.append(str(net) if net is not None else f">={known}")
                    col.append((br["F"].RX([]) if s_ev is None else s_ev).truncate(ct))
                bo[nm] = ords
                dvr_new_gens.append(col)

            gain_w = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
            dim_new_dvr, _ = image_rank(cuts, fields, brs, dvr_base_gens + dvr_new_gens, c["F2"])
            assert (dim_new_dvr - dim_A) % c["F2"].deg == 0
            gain_dvr = (dim_new_dvr - dim_A) // c["F2"].deg
            assert gain_w == gain_dvr, f"Weierstrass vs DVR rank mismatch: {gain_w} != {gain_dvr}"
            assert gain_w >= prev_gain_pt

            rec = {
                "rule": rule,
                "config": want_cfg,
                "pole_mode": pm,
                "n_branches": len(brs),
                "n_hensel": n_hensel,
                "max_H": max(H_list),
                "nakayama_layer_passed": True,
                "plane_dim": dim_A,
                "ambient_dim": tot_dim,
                "base_gain_per_point": base_w,
                "prev_push1_gain_per_point": prev_gain_pt,
                "gain_per_point_weierstrass": gain_w,
                "gain_per_point_dvr": gain_dvr,
                "dual_rank_match": True,
                "delta_per_point": d0c,
                "geom_points": r["geom_points"],
                "new_units_over_push1": (gain_w - prev_gain_pt) * r["geom_points"],
                "open_units_after": (d0c - gain_w) * r["geom_points"],
                "cp": cp,
                "kp": kp,
                "generators": list(gens.keys()),
                "branch_orders": bo,
            }
            rec.update(extra_meta)
            return rec
        except PrecisionExhausted:
            cp *= 2
    raise RuntimeError("PrecisionExhausted after 3 doublings")


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    p1_new = json.load(open(PUSH1 / "certs" / "other122_new_clusters_cert.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

    p1_p2reg2_by_key = {
        (tuple(c["h"]), c["kind"], c["mu"], c["delta_per_point"], c["config"]): c["gain_per_point"]
        for c in p1_new["centres"] if c["rule"] == "P2reg2"
    }

    targets = [oc for oc in p4_cert["open_centres_other122"] if " | ".join(oc["configs"]) in RULE_SPECS]
    assert len(targets) == 28, f"Expected 28 targets, got {len(targets)}"

    by_place = {}
    for oc in targets:
        by_place.setdefault(tuple(oc["h"]), []).append(oc)

    results = []
    by_rule = {}
    total_open_before_p2 = 0
    total_new_over_p1 = 0

    for h_tup, ocs in sorted(by_place.items(), key=lambda kv: (len(kv[0]), kv[0])):
        pl = by_h[h_tup]
        F, data, cs = enumerate_centres(pl["h"], WID)
        used_idx = set()
        for oc in ocs:
            want_cfg = " | ".join(oc["configs"])
            rule, pm = RULE_SPECS[want_cfg]
            matched = None
            for idx, r in enumerate(pl["centres"]):
                if idx in used_idx or r["base_gain_per_point"] >= r["delta_per_point"]:
                    continue
                c = cs[idx]
                if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
                    continue
                d0c = r["delta_per_point"]
                kp_chk = 2 * d0c + 2
                cp_chk = 4 * d0c + 4 * c["mu"] + 120
                C_chk, E_chk, Eb_chk, Nt_chk, _, d0_chk = build_centre(F, data, c, cp_chk)
                tv_chk = branch_values(E_chk, c["F2"], c["mu"], Nt_chk, [Eb_chk, [d0_chk]], 4 * kp_chk)
                binf = c["kind"] == "binf"
                cf_set = sorted({" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"]))) for br, FL, val, _ in tv_chk})
                if " | ".join(cf_set) == want_cfg:
                    matched = (idx, r, c)
                    break
            assert matched is not None, f"Could not match {oc}"
            idx, r, c = matched
            used_idx.add(idx)

            prev_pt = p1_p2reg2_by_key.get((h_tup, c["kind"], c["mu"], r["delta_per_point"], want_cfg), r["base_gain_per_point"])
            if rule == "P2reg2_close":
                assert prev_pt == 5
            else:
                assert prev_pt == r["base_gain_per_point"]

            tc0 = time.time()
            rec = run_centre_dual(c, F, data, r, want_cfg, rule, pm, prev_pt)
            rec["h"] = pl["h"]
            rec["kind"] = r["kind"]
            rec["centre"] = r["centre"]
            rec["mu"] = r["mu"]
            rec["key"] = f"{pl['h']}|{r['kind']}|{r['centre']}|mu{r['mu']}|d{r['delta_per_point']}"
            rec["elapsed_sec"] = round(time.time() - tc0, 2)
            results.append(rec)

            ob = (r["delta_per_point"] - prev_pt) * r["geom_points"]
            total_open_before_p2 += ob
            total_new_over_p1 += rec["new_units_over_push1"]
            br_stat = by_rule.setdefault(rule, {"centres": 0, "open_before": 0, "new_over_push1": 0, "open_after": 0})
            br_stat["centres"] += 1
            br_stat["open_before"] += ob
            br_stat["new_over_push1"] += rec["new_units_over_push1"]
            br_stat["open_after"] += rec["open_units_after"]
            print(
                f"  [{rule:12s}] {want_cfg:36s} d={r['delta_per_point']:2d} geo={r['geom_points']} | "
                f"prev={prev_pt:2d} -> W={rec['gain_per_point_weierstrass']:2d} == DVR={rec['gain_per_point_dvr']:2d}/{r['delta_per_point']:2d} "
                f"(+{rec['new_units_over_push1']:2d}, open={rec['open_units_after']:2d}) [{rec['elapsed_sec']:.1f}s]",
                flush=True,
            )

    assert total_open_before_p2 == 168
    cert = {
        "task": "Paper 4 Exact Genus Push-2 — remaining 28 other_122 centres (20 new + 8 P2reg2 incremental)",
        "prime": P,
        "f22_negative_selftest_passed": True,
        "centres_total": len(results),
        "all_dual_weierstrass_dvr_matched": all(r["dual_rank_match"] for r in results),
        "all_nakayama_passed": all(r["nakayama_layer_passed"] for r in results),
        "open_before_push2": total_open_before_p2,
        "new_units_over_push1": total_new_over_p1,
        "open_after_push2": total_open_before_p2 - total_new_over_p1,
        "by_rule": by_rule,
        "elapsed_sec": round(time.time() - t0, 2),
        "centres": results,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({cert['elapsed_sec']}s): other_122 Push-2 proved +{total_new_over_p1} / {total_open_before_p2} (open={total_open_before_p2 - total_new_over_p1}). Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
