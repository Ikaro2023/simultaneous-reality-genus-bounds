#!/usr/bin/env python3
"""Fast exploratory probe of remaining high-yield open cluster strata in other_122:
  1. R^1 reg^4       (136 units)  -- Lemma C1
  2. {0,25,inf}^2 R^2 reg^1 (60 units) -- Lemma P2R2
  3. {0,25,inf}^2 R^1 reg^2 (40 units) -- Lemma P2reg2
  4. {0,25,inf}^3 R^1 reg^1 (90 units) -- Lemma P3
"""
import json
import sys
import time
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"))
import flint
flint.ctx.threads = 1
from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_gens import f_elements, translate, vartheta

def invert(C, f, tau):
    return [f[4], f[3], f[2], f[1], f[0]], tau
from p4_inspect import branch_orders, orders_nonneg, reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import fer_deriv, disc_fstar, pair_invariants

cert = json.load(open(str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib" / "p4_06_certificate.json")))
bs = json.load(open(str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib" / "base_sweep.json")))
by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}


def find_one_centre(cfg_str):
    ocs = [oc for oc in cert["open_centres_other122"] if oc["configs"] == [cfg_str]]
    print(f"\n=== {cfg_str}: {len(ocs)} open centres, total open={sum((x['delta_per_point']-x['proved_per_point'])*x['geom_points'] for x in ocs)} ===")
    for oc in sorted(ocs, key=lambda x: (len(x["h"]), x["delta_per_point"])):
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], WID)
        for idx, r in enumerate(pl["centres"]):
            if r["base_gain_per_point"] >= r["delta_per_point"]:
                continue
            c = cs[idx]
            if c["mu"] != oc["mu"] or r["delta_per_point"] != oc["delta_per_point"] or c["kind"] != oc["kind"]:
                continue
            d0c = r["delta_per_point"]
            kp = 2 * d0c + 2
            cp = 10 * d0c + 4 * c["mu"] + 200
            binf = c["kind"] == "binf"
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
            te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
            tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], 4 * kp)
            confs = [config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"])) for br, FL, val, o in tv]
            strs = sorted({" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in cf) for cf in confs})
            if strs == [cfg_str]:
                return oc, r, c, C, E_sh, te, se, d0c, kp, binf
    return None


def probe_r1reg4():
    res = find_one_centre("R^1 reg^4")
    if not res:
        return
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = res
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    pi = pair_invariants(C, f, se, kp)
    Pr, S, tb, Fd = pi["Pr"], pi["S"], pi["tb"], pi["Fd"]
    # Centroid c4 = -f3 / (4 * f4)
    c4 = C.div(C.scal(f[3], C.K(P - 1)), C.scal(f[4], C.K(4)), kp + 8)
    g, tc = translate(C, f, se, c4)
    z4, f3, f2, f1, f0 = f[4], f[3], f[2], f[1], f[0]
    m = C.mul
    I = C.add(C.sub(C.scal(m(z4, f0), C.K(12)), C.scal(m(f3, f1), C.K(3))), m(f2, f2))
    J = C.scal(m(m(z4, f2), f0), C.K(72))
    J = C.add(J, C.scal(m(m(f3, f2), f1), C.K(9)))
    J = C.sub(J, C.scal(m(m(z4, f1), f1), C.K(27)))
    J = C.sub(J, C.scal(m(m(f3, f3), f0), C.K(27)))
    J = C.sub(J, C.scal(m(m(f2, f2), f2), C.K(2)))
    Pr2 = m(Pr, Pr)
    Pr3 = m(Pr2, Pr)
    # Also check orders of S, tb, g2, g1, g0, Pr, Fd!
    for nm, el in [("S", S), ("tb", tb), ("g2", g[2]), ("g1", g[1]), ("g0", g[0]), ("Pr", Pr), ("Fd", Fd), ("I", I), ("J", J)]:
        print(f"  raw {nm:4s}: {branch_orders(C, el, E_sh, c['mu'], 4 * kp + 40)}")
    cands = {
        "Fd/Pr": C.div(Fd, Pr, kp + 8),
        "S2/Pr": C.div(m(S, S), Pr, kp + 8),
        "tb2/Pr": C.div(m(tb, tb), Pr, kp + 8),
        "S*tb/Pr": C.div(m(S, tb), Pr, kp + 8),
        "I/Pr": C.div(I, Pr, kp + 8),
        "g0/Pr": C.div(g[0], Pr, kp + 8),
        "g2^2/Pr": C.div(m(g[2], g[2]), Pr, kp + 8),
        "g2*S/Pr": C.div(m(g[2], S), Pr, kp + 8),
        "g2*tb/Pr": C.div(m(g[2], tb), Pr, kp + 8),
        "g1^2*S/Pr^2": C.div(m(m(g[1], g[1]), S), Pr2, kp + 8),
        "g1^2*tb/Pr^2": C.div(m(m(g[1], g[1]), tb), Pr2, kp + 8),
        "g1^2*g2/Pr^2": C.div(m(m(g[1], g[1]), g[2]), Pr2, kp + 8),
        "g1^4/Pr^3": C.div(m(m(g[1], g[1]), m(g[1], g[1])), Pr3, kp + 8),
        "J^2/Pr^3": C.div(m(J, J), Pr3, kp + 8),
        "J*g1^2/Pr^3": C.div(m(J, m(g[1], g[1])), Pr3, kp + 8),
        # What if Pr/Fd is ALSO integral (i.e. equal-depth)?
        "Pr/Fd": C.div(Pr, Fd, kp + 8),
        "S2/Fd": C.div(m(S, S), Fd, kp + 8),
        "g0/Fd": C.div(g[0], Fd, kp + 8),
    }
    good_both = []
    good_all = []
    for nm, el in cands.items():
        bo = branch_orders(C, el, E_sh, c["mu"], 4 * kp + 40)
        ok = orders_nonneg(bo)
        print(f"  {nm:14s}: ok={ok} orders={bo}")
        if ok:
            good_all.append(el)
            if "/Pr" in nm:
                good_both.append(el)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    g_both = span_gain_lazy(C, [te, se] + good_both, d0c, kp)
    g_all = span_gain_lazy(C, [te, se] + good_all, d0c, kp)
    print(f"  >>> h={oc['h']} d={d0c} geo={r['geom_points']}: base={base} -> Pr-only={g_both}/{d0c} | all={g_all}/{d0c}")


def probe_pole2_r2(cfg_str, pole_mode):
    res = find_one_centre(cfg_str)
    if not res:
        return
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = res
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    cel = C.add(C.const(c["r0"]), C.u_pow(1))
    gR, tcR = translate(C, f, se, cel)
    if pole_mode == "0":
        gp, tcp = f, se
    elif pole_mode == "25":
        gp, tcp = translate(C, f, se, C.const(C.K(25)))
    else:
        gp, tcp = invert(C, f, se)
    m = C.mul
    thp = vartheta(C, gp, tcp, kp + 8)
    wR = C.div(gR[0], gR[1], kp + 8)
    # v(gp[0]) = 2E, v(gp[1]) = E, v(gR[0]) = d, 3d = 2E => E = 3d/2
    cands = {
        "vartheta_p": thp,
        "g0/g1@R": wR,
        "gp0/gR0": C.div(gp[0], gR[0], kp + 8),
        "gp1/gR0": C.div(gp[1], gR[0], kp + 8),
        "gp1^2/gp0": C.div(m(gp[1], gp[1]), gp[0], kp + 8),
        "gp1^2/gR0^3": C.div(m(gp[1], gp[1]), m(m(gR[0], gR[0]), gR[0]), kp + 8),
        "gp0/gR0^3": C.div(gp[0], m(m(gR[0], gR[0]), gR[0]), kp + 8),
        "gR0^3/gp0": C.div(m(m(gR[0], gR[0]), gR[0]), gp[0], kp + 8),
        "gR0^3/gp1^2": C.div(m(m(gR[0], gR[0]), gR[0]), m(gp[1], gp[1]), kp + 8),
    }
    good = []
    for nm, el in cands.items():
        bo = branch_orders(C, el, E_sh, c["mu"], 4 * kp + 40)
        ok = orders_nonneg(bo)
        print(f"  {nm:14s}: ok={ok} orders={bo}")
        if ok:
            good.append(el)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    gain = span_gain_lazy(C, [te, se] + good, d0c, kp)
    print(f"  >>> {cfg_str} h={oc['h']} d={d0c} geo={r['geom_points']}: base={base} -> gain={gain}/{d0c}")


def probe_pole2_reg2(cfg_str, pole_mode):
    res = find_one_centre(cfg_str)
    if not res:
        return
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = res
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    pi = pair_invariants(C, f, se, kp)
    Pr, S, tb, Fd = pi["Pr"], pi["S"], pi["tb"], pi["Fd"]
    if pole_mode == "0":
        gp, tcp = f, se
    elif pole_mode == "25":
        gp, tcp = translate(C, f, se, C.const(C.K(25)))
    else:
        gp, tcp = invert(C, f, se)
    m = C.mul
    thp = vartheta(C, gp, tcp, kp + 8)
    for nm, el in [("gp0", gp[0]), ("gp1", gp[1]), ("Pr", Pr), ("Fd", Fd), ("S", S), ("tb", tb)]:
        print(f"  raw {nm:4s}: {branch_orders(C, el, E_sh, c['mu'], 4 * kp + 40)}")
    # v(gp0)=2E, v(gp1)=E, v(xi_1-xi_2)=E, v(eta_1-eta_2)=d, 3d=2E => E=3d/2
    # cross-paired {xi1,eta1}|{xi2,eta2}: Fd = (xi1-xi2)(xi1-eta2)(eta1-xi2)(eta1-eta2) => v(Fd)=E+d=5d/2!
    # Pr = (xi1-eta1)^2 (xi2-eta2)^2 => v(Pr) = 0! (unit!)
    # Wait! What about Disc = Pr * Fd^2 => v(Disc) = 2E + 2d = 5d!
    cands = {
        "vartheta_p": thp,
        "gp1^2/gp0": C.div(m(gp[1], gp[1]), gp[0], kp + 8),
        "gp0^5/Fd^6": C.div(m(m(gp[0], gp[0]), m(m(gp[0], gp[0]), gp[0])), m(m(Fd, Fd), m(m(Fd, Fd), m(Fd, Fd))), kp + 8),
        "gp0/Fd": C.div(gp[0], Fd, kp + 8),
        "Fd/gp1": C.div(Fd, gp[1], kp + 8),
        "Fd^2/gp0^2": C.div(m(Fd, Fd), m(gp[0], gp[0]), kp + 8),
        "Fd^3/gp0^2": C.div(m(m(Fd, Fd), Fd), m(gp[0], gp[0]), kp + 8),
        "gp0^2/Fd^2": C.div(m(gp[0], gp[0]), m(Fd, Fd), kp + 8),
        "gp0^3/Fd^3": C.div(m(m(gp[0], gp[0]), gp[0]), m(m(Fd, Fd), Fd), kp + 8),
        "gp0*gp1/Fd^2": C.div(m(gp[0], gp[1]), m(Fd, Fd), kp + 8),
    }
    good = []
    for nm, el in cands.items():
        bo = branch_orders(C, el, E_sh, c["mu"], 4 * kp + 40)
        ok = orders_nonneg(bo)
        print(f"  {nm:14s}: ok={ok} orders={bo}")
        if ok:
            good.append(el)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    gain = span_gain_lazy(C, [te, se] + good, d0c, kp)
    print(f"  >>> {cfg_str} h={oc['h']} d={d0c} geo={r['geom_points']}: base={base} -> gain={gain}/{d0c}")


if __name__ == "__main__":
    probe_r1reg4()
    probe_pole2_r2("0^2 R^2 reg^1", "0")
    probe_pole2_r2("25^2 R^2 reg^1", "25")
    probe_pole2_r2("R^2 inf^2 reg^1", "inf")
    probe_pole2_reg2("0^2 R^1 reg^2", "0")
    probe_pole2_reg2("25^2 R^1 reg^2", "25")
    probe_pole2_reg2("R^1 inf^2 reg^2", "inf")
