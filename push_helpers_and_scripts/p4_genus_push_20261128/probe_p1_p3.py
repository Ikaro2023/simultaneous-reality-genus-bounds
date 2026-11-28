#!/usr/bin/env python3
"""Probe P1R2 (60), P1R3 (64), P2reg2 (40 with gp1*vartheta_p), and P3 (90) + SymPy Q_gamma check."""
import json
import sys
import sympy as sp
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"))
import flint
flint.ctx.threads = 1
from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_alg import span_gain_lazy
from p4_gens import f_elements, translate, vartheta
from p4_inspect import branch_orders, orders_nonneg, reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import fer_deriv, pair_invariants

cert = json.load(open(str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib" / "p4_06_certificate.json")))
bs = json.load(open(str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib" / "base_sweep.json")))
by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}


def invert(C, f, tau):
    return [f[4], f[3], f[2], f[1], f[0]], tau


def pole_poly(C, f, se, pole_mode):
    if pole_mode == "0":
        return f, se
    elif pole_mode == "25":
        return translate(C, f, se, C.const(C.K(25)))
    else:
        return invert(C, f, se)


def find_one_centre(cfg_str):
    ocs = [oc for oc in cert["open_centres_other122"] if oc["configs"] == [cfg_str]]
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


def probe_P1R2(cfg_str, pm):
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = find_one_centre(cfg_str)
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    gp, tcp = pole_poly(C, f, se, pm)
    gR, tcR = translate(C, f, se, C.add(C.const(c["r0"]), C.u_pow(1)))
    Fd = fer_deriv(C, gp, tcp)
    m = C.mul
    thp = vartheta(C, gp, tcp, kp + 8)
    thR = vartheta(C, gR, tcR, kp + 8)
    gR0_3 = m(m(gR[0], gR[0]), gR[0])
    Fd3 = m(m(Fd, Fd), Fd)
    cands = {
        "gp0/gR0^3": C.div(gp[0], gR0_3, kp + 8),
        "gR0^3/gp0": C.div(gR0_3, gp[0], kp + 8),
        "Fd/gR0": C.div(Fd, gR[0], kp + 8),
        "gR0/Fd": C.div(gR[0], Fd, kp + 8),
        "gp0/Fd^3": C.div(gp[0], Fd3, kp + 8),
        "gp0*thp": m(gp[0], thp),
        "gR0*thR_or_gp0*thR": m(gp[0] if pm == "inf" else gR[0], thR),
        "gR0/gR1": C.div(gR[0], gR[1], kp + 8),
    }
    good = []
    for nm, el in cands.items():
        bo = branch_orders(C, el, E_sh, c["mu"], 4 * kp + 40)
        assert orders_nonneg(bo), f"{cfg_str} {nm} pole: {bo}"
        good.append(el)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    gain = span_gain_lazy(C, [te, se] + good, d0c, kp)
    print(f"P1R2 {cfg_str:18s} h={oc['h']} d={d0c}: base={base} -> gain={gain}/{d0c}")


def probe_P1R3(cfg_str, pm):
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = find_one_centre(cfg_str)
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    gp, tcp = pole_poly(C, f, se, pm)
    pi = pair_invariants(C, gp, tcp, kp)
    Pr, S, tb, Fd = pi["Pr"], pi["S"], pi["tb"], pi["Fd"]
    m = C.mul
    thp = vartheta(C, gp, tcp, kp + 8)
    Fd2 = m(Fd, Fd)
    Pr2 = m(Pr, Pr)
    tb2 = m(tb, tb)
    tb4 = m(tb2, tb2)
    cands = {
        "gp0/Fd^2": C.div(gp[0], Fd2, kp + 8),
        "Fd^2/gp0": C.div(Fd2, gp[0], kp + 8),
        "Pr/Fd": C.div(Pr, Fd, kp + 8),
        "Fd/Pr": C.div(Fd, Pr, kp + 8),
        "gp0/Pr^2": C.div(gp[0], Pr2, kp + 8),
        "Pr^2/gp0": C.div(Pr2, gp[0], kp + 8),
        "tb^2/Fd": C.div(tb2, Fd, kp + 8),
        "tb^2/Pr": C.div(tb2, Pr, kp + 8),
        "tb^4/gp0": C.div(tb4, gp[0], kp + 8),
        "gp0*thp": m(gp[0], thp),
    }
    good = []
    for nm, el in cands.items():
        bo = branch_orders(C, el, E_sh, c["mu"], 4 * kp + 40)
        assert orders_nonneg(bo), f"{cfg_str} {nm} pole: {bo}"
        good.append(el)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    gain = span_gain_lazy(C, [te, se] + good, d0c, kp)
    print(f"P1R3 {cfg_str:18s} h={oc['h']} d={d0c}: base={base} -> gain={gain}/{d0c}")


def probe_P2reg2_full(cfg_str, pm):
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = find_one_centre(cfg_str)
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    gp, tcp = pole_poly(C, f, se, pm)
    Fd = fer_deriv(C, gp, tcp)
    thp = vartheta(C, gp, tcp, kp + 8)
    m = C.mul
    gp0_2 = m(gp[0], gp[0])
    gp0_5 = m(m(gp0_2, gp0_2), gp[0])
    Fd2 = m(Fd, Fd)
    Fd3 = m(Fd2, Fd)
    Fd6 = m(Fd3, Fd3)
    cands = {
        "gp1^2/gp0": C.div(m(gp[1], gp[1]), gp[0], kp + 8),
        "gp1*thp": m(gp[1], thp),
        "Fd*thp": m(Fd, thp),
        "Fd/gp1": C.div(Fd, gp[1], kp + 8),
        "Fd^3/gp0^2": C.div(Fd3, gp0_2, kp + 8),
        "Fd^6/gp0^5": C.div(Fd6, gp0_5, kp + 8),
    }
    good = []
    for nm, el in cands.items():
        bo = branch_orders(C, el, E_sh, c["mu"], 4 * kp + 40)
        assert orders_nonneg(bo), f"{cfg_str} {nm} pole: {bo}"
        good.append(el)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    gain = span_gain_lazy(C, [te, se] + good, d0c, kp)
    print(f"P2reg2 {cfg_str:16s} h={oc['h']} d={d0c}: base={base} -> gain={gain}/{d0c}")


def probe_P3(cfg_str, pm):
    oc, r, c, C, E_sh, te, se, d0c, kp, binf = find_one_centre(cfg_str)
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    gp, tcp = pole_poly(C, f, se, pm)
    pi = pair_invariants(C, gp, tcp, kp)
    Pr, S, tb, Fd = pi["Pr"], pi["S"], pi["tb"], pi["Fd"]
    thp = vartheta(C, gp, tcp, kp + 8)
    print(f"\nP3 {cfg_str} h={oc['h']} d={d0c}:")
    for nm, el in [("gp0", gp[0]), ("gp1", gp[1]), ("gp2", gp[2]), ("Fd", Fd), ("Pr", Pr), ("S", S), ("tb", tb), ("thp", thp)]:
        print(f"  raw {nm:4s}: {branch_orders(C, el, E_sh, c['mu'], 4 * kp + 40)}")
    # Test standard triple-pole ratios assuming equal depth E:
    # v(gp0)=3E, v(gp1)=2E, v(gp2)=E, v(Fd)=2E, v(Pr)=2E, v(thp)=-E
    m = C.mul
    cands = {
        "gp2*thp": m(gp[2], thp),
        "gp1/gp2^2": C.div(gp[1], m(gp[2], gp[2]), kp + 8),
        "gp0/gp2^3": C.div(gp[0], m(m(gp[2], gp[2]), gp[2]), kp + 8),
        "gp2^2/gp1": C.div(m(gp[2], gp[2]), gp[1], kp + 8),
        "gp1^3/gp0^2": C.div(m(m(gp[1], gp[1]), gp[1]), m(gp[0], gp[0]), kp + 8),
        "gp0*gp2/gp1^2": C.div(m(gp[0], gp[2]), m(gp[1], gp[1]), kp + 8),
        "gp0/gp1": C.div(gp[0], gp[1], kp + 8),
        "gp1/gp2": C.div(gp[1], gp[2], kp + 8),
        "Fd/gp1": C.div(Fd, gp[1], kp + 8),
        "gp1/Fd": C.div(gp[1], Fd, kp + 8),
        "Pr/gp1": C.div(Pr, gp[1], kp + 8),
        "gp1/Pr": C.div(gp[1], Pr, kp + 8),
        "Fd/gp2^2": C.div(Fd, m(gp[2], gp[2]), kp + 8),
        "Pr/gp2^2": C.div(Pr, m(gp[2], gp[2]), kp + 8),
        "Fd/Pr": C.div(Fd, Pr, kp + 8),
        "Pr/Fd": C.div(Pr, Fd, kp + 8),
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
    print(f"  >>> P3 {cfg_str} h={oc['h']} d={d0c}: base={base} -> gain={gain}/{d0c}")


if __name__ == "__main__":
    for cfg, pm in [("0^1 R^2 reg^2", "0"), ("25^1 R^2 reg^2", "25"), ("R^2 inf^1 reg^2", "inf")]:
        probe_P1R2(cfg, pm)
    for cfg, pm in [("0^1 R^1 reg^3", "0"), ("25^1 R^1 reg^3", "25"), ("R^1 inf^1 reg^3", "inf")]:
        probe_P1R3(cfg, pm)
    for cfg, pm in [("0^2 R^1 reg^2", "0"), ("25^2 R^1 reg^2", "25"), ("R^1 inf^2 reg^2", "inf")]:
        probe_P2reg2_full(cfg, pm)
    for cfg, pm in [("0^3 R^1 reg^1", "0"), ("25^3 R^1 reg^1", "25"), ("R^1 inf^3 reg^1", "inf")]:
        probe_P3(cfg, pm)
