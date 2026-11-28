#!/usr/bin/env python3
"""Fresh Weierstrass + Hensel-verified branch certification for six new all-valuation cluster lemmas
on other_122 (disjoint from T5's C2/C3/C4 and from PQ=0):

  - C1     : R^1 reg^4                          (3 centres,  8 geom pts, 136 open units)
  - P1R2   : {0, 25, inf}^1 R^2 reg^2           (9 centres, 20 geom pts,  60 open units)
  - P1R3   : {0, 25, inf}^1 R^1 reg^3           (6 centres, 16 geom pts,  64 open units)
  - P2R2   : {0, 25, inf}^2 R^2 reg^1           (8 centres, 12 geom pts,  60 open units)
  - P2reg2 : {0, 25, inf}^2 R^1 reg^2           (8 centres, 12 geom pts,  40 open units)
  - P3     : {0, 25, inf}^3 R^1 reg^1           (5 centres,  6 geom pts,  90 open units)
  Total targeted in other_122: 39 centres, 74 geom pts, 450 open units.

Every centre is computed fresh from frozen companion tables (zero stale resume). For every centre:
  1. Verifies exact (h, kind, beta, mu, delta_per_point, base_gain_per_point) against P4-06 / base_sweep.
  2. Independently certifies branch completeness (sum q_tot * F.deg == mu * F2.deg), exact residual
     E(u(s), y(s)) == 0 mod s^n, and strict Hensel bound n > 2*H + 1 (closing Codex F22).
  3. Verifies EVERY special branch has the lemma's EXACT reduced configuration (F04 lying-over).
  4. Verifies every constructed generator is pole-free on every certified branch.
  5. Computes the certified local rank via T5's hardened Weierstrass engine (p4_alg.span_gain_lazy).
"""
import hashlib
import json
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
sys.path.insert(0, str(T5_LIB))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_gens import f_elements, translate, vartheta
from p4_inspect import branch_orders, orders_nonneg, reduced_quintic, branch_values
from p4_branches import extract_branches
from p4_stage2 import config
from t5_gens import fer_deriv, pair_invariants

HERE = Path(__file__).resolve().parent
OUT_DIR = HERE / "certs"
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT = OUT_DIR / "other122_new_clusters_cert.json"

RULE_MAP = {
    "R^1 reg^4":       ("C1", None),
    "0^1 R^2 reg^2":   ("P1R2", "0"),
    "25^1 R^2 reg^2":  ("P1R2", "25"),
    "R^2 inf^1 reg^2": ("P1R2", "inf"),
    "0^1 R^1 reg^3":   ("P1R3", "0"),
    "25^1 R^1 reg^3":  ("P1R3", "25"),
    "R^1 inf^1 reg^3": ("P1R3", "inf"),
    "0^2 R^2 reg^1":   ("P2R2", "0"),
    "25^2 R^2 reg^1":  ("P2R2", "25"),
    "R^2 inf^2 reg^1": ("P2R2", "inf"),
    "0^2 R^1 reg^2":   ("P2reg2", "0"),
    "25^2 R^1 reg^2":  ("P2reg2", "25"),
    "R^1 inf^2 reg^2": ("P2reg2", "inf"),
    "0^3 R^1 reg^1":   ("P3", "0"),
    "25^3 R^1 reg^1":  ("P3", "25"),
    "R^1 inf^3 reg^1": ("P3", "inf"),
}


def order(f):
    return next((i for i, x in enumerate(f.coeffs()) if not x.is_zero()), None)


def branch_eval(rows, br, n):
    F = br["F"]
    rx = F.RX
    u, y = br["u_s"], br["y_s"]
    e = br["q_tot"]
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


def certify_branches_hensel(E_sh, F2, mu, min_n):
    """Independent Hensel certification closing Codex F22: complete ramification sum, E=0 mod s^n, n > 2H+1."""
    n = max(64, min_n)
    while n <= 2048:
        brs = extract_branches(E_sh, F2, mu, n)
        if sum(br["q_tot"] * br["F"].deg for br in brs) == mu * F2.deg:
            dE = [j * E_sh[j] for j in range(1, len(E_sh))]
            ok = True
            max_H = 0
            for br in brs:
                if branch_eval(E_sh, br, n):
                    raise AssertionError("Branch residual E(u,y) != 0 mod s^n")
                H = order(branch_eval(dE, br, n))
                if H is None or n <= 2 * H + 1:
                    ok = False
                    break
                max_H = max(max_H, H)
            if ok:
                return len(brs), n, max_H
        n *= 2
    raise RuntimeError("Hensel branch certification failed up to n=2048")


def invert(C, f, tau):
    return [f[4], f[3], f[2], f[1], f[0]], tau


def pole_poly(C, f, se, pm):
    if pm == "0":
        return f, se
    if pm == "25":
        return translate(C, f, se, C.const(C.K(25)))
    return invert(C, f, se)


def build_gens(C, f, se, r0, kp, rule, pm):
    m = C.mul
    pb = kp + 10
    if rule == "C1":
        pi = pair_invariants(C, f, se, kp)
        Pr, S, tb, Fd = pi["Pr"], pi["S"], pi["tb"], pi["Fd"]
        c4 = C.div(C.scal(f[3], C.K(P - 1)), C.scal(f[4], C.K(4)), pb)
        g, _ = translate(C, f, se, c4)
        z4, f3, f2, f1, f0 = f[4], f[3], f[2], f[1], f[0]
        I = C.add(C.sub(C.scal(m(z4, f0), C.K(12)), C.scal(m(f3, f1), C.K(3))), m(f2, f2))
        J = C.scal(m(m(z4, f2), f0), C.K(72))
        J = C.add(J, C.scal(m(m(f3, f2), f1), C.K(9)))
        J = C.sub(J, C.scal(m(m(z4, f1), f1), C.K(27)))
        J = C.sub(J, C.scal(m(m(f3, f3), f0), C.K(27)))
        J = C.sub(J, C.scal(m(m(f2, f2), f2), C.K(2)))
        Pr2 = m(Pr, Pr)
        Pr3 = m(Pr2, Pr)
        g1_2 = m(g[1], g[1])
        return {
            "Fd/Pr": C.div(Fd, Pr, pb),
            "S^2/Pr": C.div(m(S, S), Pr, pb),
            "tb^2/Pr": C.div(m(tb, tb), Pr, pb),
            "S*tb/Pr": C.div(m(S, tb), Pr, pb),
            "I/Pr": C.div(I, Pr, pb),
            "g0/Pr": C.div(g[0], Pr, pb),
            "g2^2/Pr": C.div(m(g[2], g[2]), Pr, pb),
            "g2*S/Pr": C.div(m(g[2], S), Pr, pb),
            "g2*tb/Pr": C.div(m(g[2], tb), Pr, pb),
            "g1^2*S/Pr^2": C.div(m(g1_2, S), Pr2, pb),
            "g1^2*tb/Pr^2": C.div(m(g1_2, tb), Pr2, pb),
            "g1^2*g2/Pr^2": C.div(m(g1_2, g[2]), Pr2, pb),
            "g1^4/Pr^3": C.div(m(g1_2, g1_2), Pr3, pb),
            "J^2/Pr^3": C.div(m(J, J), Pr3, pb),
            "J*g1^2/Pr^3": C.div(m(J, g1_2), Pr3, pb),
        }

    gp, tcp = pole_poly(C, f, se, pm)
    thp = vartheta(C, gp, tcp, pb)

    if rule == "P1R2":
        gR, tcR = translate(C, f, se, C.add(C.const(r0), C.u_pow(1)))
        Fd = fer_deriv(C, gp, tcp)
        thR = vartheta(C, gR, tcR, pb)
        gR0_3 = m(m(gR[0], gR[0]), gR[0])
        Fd3 = m(m(Fd, Fd), Fd)
        return {
            "gp0/gR0^3": C.div(gp[0], gR0_3, pb),
            "gR0^3/gp0": C.div(gR0_3, gp[0], pb),
            "Fd/gR0": C.div(Fd, gR[0], pb),
            "gR0/Fd": C.div(gR[0], Fd, pb),
            "gp0/Fd^3": C.div(gp[0], Fd3, pb),
            "gp0*thp": m(gp[0], thp),
            "thR_scaled": m(gp[0] if pm == "inf" else gR[0], thR),
            "gR0/gR1": C.div(gR[0], gR[1], pb),
        }

    if rule == "P1R3":
        pi = pair_invariants(C, gp, tcp, kp)
        Pr, tb, Fd = pi["Pr"], pi["tb"], pi["Fd"]
        Fd2 = m(Fd, Fd)
        Pr2 = m(Pr, Pr)
        tb2 = m(tb, tb)
        tb4 = m(tb2, tb2)
        return {
            "gp0/Fd^2": C.div(gp[0], Fd2, pb),
            "Fd^2/gp0": C.div(Fd2, gp[0], pb),
            "Pr/Fd": C.div(Pr, Fd, pb),
            "Fd/Pr": C.div(Fd, Pr, pb),
            "gp0/Pr^2": C.div(gp[0], Pr2, pb),
            "Pr^2/gp0": C.div(Pr2, gp[0], pb),
            "tb^2/Fd": C.div(tb2, Fd, pb),
            "tb^2/Pr": C.div(tb2, Pr, pb),
            "tb^4/gp0": C.div(tb4, gp[0], pb),
            "gp0*thp": m(gp[0], thp),
        }

    if rule == "P2R2":
        gR, _ = translate(C, f, se, C.add(C.const(r0), C.u_pow(1)))
        Fd = fer_deriv(C, gp, tcp)
        gp1_2 = m(gp[1], gp[1])
        gR0_3 = m(m(gR[0], gR[0]), gR[0])
        return {
            "gR0/gR1": C.div(gR[0], gR[1], pb),
            "gp0/gR0": C.div(gp[0], gR[0], pb),
            "gp1/gR0": C.div(gp[1], gR[0], pb),
            "gp1^2/gp0": C.div(gp1_2, gp[0], pb),
            "gp0/gp1^2": C.div(gp[0], gp1_2, pb),
            "gp1^2/gR0^3": C.div(gp1_2, gR0_3, pb),
            "gR0^3/gp1^2": C.div(gR0_3, gp1_2, pb),
            "gp0/gR0^3": C.div(gp[0], gR0_3, pb),
            "gR0^3/gp0": C.div(gR0_3, gp[0], pb),
            "Fd/gp1": C.div(Fd, gp[1], pb),
            "gp1/Fd": C.div(gp[1], Fd, pb),
            "gp1*thp": m(gp[1], thp),
        }

    if rule == "P2reg2":
        Fd = fer_deriv(C, gp, tcp)
        gp1_2 = m(gp[1], gp[1])
        gp0_2 = m(gp[0], gp[0])
        gp0_5 = m(m(gp0_2, gp0_2), gp[0])
        Fd2 = m(Fd, Fd)
        Fd3 = m(Fd2, Fd)
        Fd6 = m(Fd3, Fd3)
        return {
            "gp1^2/gp0": C.div(gp1_2, gp[0], pb),
            "gp0/gp1^2": C.div(gp[0], gp1_2, pb),
            "gp1*thp": m(gp[1], thp),
            "Fd*thp": m(Fd, thp),
            "Fd/gp1": C.div(Fd, gp[1], pb),
            "Fd^3/gp0^2": C.div(Fd3, gp0_2, pb),
            "Fd^6/gp0^5": C.div(Fd6, gp0_5, pb),
        }

    if rule == "P3":
        pi = pair_invariants(C, gp, tcp, kp)
        Pr, Fd = pi["Pr"], pi["Fd"]
        gp2_2 = m(gp[2], gp[2])
        gp2_3 = m(gp2_2, gp[2])
        gp1_2 = m(gp[1], gp[1])
        gp1_3 = m(gp1_2, gp[1])
        gp0_2 = m(gp[0], gp[0])
        return {
            "gp2*thp": m(gp[2], thp),
            "gp1/gp2^2": C.div(gp[1], gp2_2, pb),
            "gp2^2/gp1": C.div(gp2_2, gp[1], pb),
            "gp0/gp2^3": C.div(gp[0], gp2_3, pb),
            "gp2^3/gp0": C.div(gp2_3, gp[0], pb),
            "gp1^3/gp0^2": C.div(gp1_3, gp0_2, pb),
            "gp0*gp2/gp1^2": C.div(m(gp[0], gp[2]), gp1_2, pb),
            "gp0/gp1": C.div(gp[0], gp[1], pb),
            "gp1/gp2": C.div(gp[1], gp[2], pb),
            "Fd/gp1": C.div(Fd, gp[1], pb),
            "gp1/Fd": C.div(gp[1], Fd, pb),
            "Pr/gp1": C.div(Pr, gp[1], pb),
            "gp1/Pr": C.div(gp[1], Pr, pb),
            "Fd/gp2^2": C.div(Fd, gp2_2, pb),
            "Pr/gp2^2": C.div(Pr, gp2_2, pb),
            "Fd/Pr": C.div(Fd, Pr, pb),
            "Pr/Fd": C.div(Pr, Fd, pb),
        }

    raise ValueError(f"Unknown rule {rule}")


def run_centre(c, F, data, r, want_cfg, rule, pm):
    d0c = r["delta_per_point"]
    kp = 2 * d0c + 2
    cp = 10 * d0c + 4 * c["mu"] + 200
    binf = c["kind"] == "binf"
    for _ in range(3):
        try:
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
            n_br, n_hensel, max_H = certify_branches_hensel(E_sh, c["F2"], c["mu"], 4 * kp + 40)
            te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
            tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], n_hensel)
            assert len(tv) == n_br
            confs = []
            for br, FL, val, o in tv:
                assert val is not None and o >= 0
                r0_br = br["emb"](c["r0"])
                q = reduced_quintic(FL.K, r0_br, None if binf else br["emb"](c["beta"]), val, binf=binf)
                cf = config(FL.K, q, r0_br)
                confs.append(" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in cf))
            assert all(s == want_cfg for s in confs), f"Config mismatch: {confs} != {want_cfg}"
            base = span_gain_lazy(C, [te, se], d0c, kp)
            assert base == r["base_gain_per_point"], (base, r["base_gain_per_point"])
            f = f_elements(C, c["r0"], c["beta"], te, binf)
            gens = build_gens(C, f, se, c["r0"], kp, rule, pm)
            bo = {}
            for nm, el in gens.items():
                ords = branch_orders(C, el, E_sh, c["mu"], n_hensel)
                assert len(ords) == n_br and orders_nonneg(ords), f"Pole for {nm}: {ords}"
                bo[nm] = [str(v) for v in ords]
            gain = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
            return {
                "rule": rule, "config": want_cfg, "pole_mode": pm,
                "n_branches": n_br, "n_hensel": n_hensel, "max_H": max_H,
                "base_gain_per_point": base, "gain_per_point": gain,
                "delta_per_point": d0c, "geom_points": r["geom_points"],
                "new_units": (gain - base) * r["geom_points"],
                "open_units": (d0c - gain) * r["geom_points"],
                "cp": cp, "kp": kp, "generators": list(gens.keys()),
                "branch_orders": bo,
            }
        except PrecisionExhausted:
            cp *= 2
    raise RuntimeError("PrecisionExhausted after 3 doublings")


def main():
    t0 = time.time()
    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

    targets = [oc for oc in p4_cert["open_centres_other122"] if len(oc["configs"]) == 1 and oc["configs"][0] in RULE_MAP]
    print(f"Targeted open centres in other_122: {len(targets)}, open units = {sum((x['delta_per_point']-x['proved_per_point'])*x['geom_points'] for x in targets)}", flush=True)

    # Group by place h so enumerate_centres runs once per place
    by_place = {}
    for oc in targets:
        by_place.setdefault(tuple(oc["h"]), []).append(oc)

    results = []
    by_rule = {}
    by_config = {}
    total_new = 0
    total_open_before = 0

    for h_tup, ocs in sorted(by_place.items(), key=lambda kv: (len(kv[0]), kv[0])):
        pl = by_h[h_tup]
        F, data, cs = enumerate_centres(pl["h"], WID)
        used_idx = set()
        for oc in ocs:
            want_cfg = oc["configs"][0]
            rule, pm = RULE_MAP[want_cfg]
            matched = None
            for idx, r in enumerate(pl["centres"]):
                if idx in used_idx or r["base_gain_per_point"] >= r["delta_per_point"]:
                    continue
                c = cs[idx]
                if c["kind"] != oc["kind"] or c["mu"] != oc["mu"] or r["delta_per_point"] != oc["delta_per_point"] or r["base_gain_per_point"] != oc["proved_per_point"]:
                    continue
                # Disambiguate multiple open centres at same place by checking config on branches
                d0c = r["delta_per_point"]
                kp_chk = 2 * d0c + 2
                cp_chk = 4 * d0c + 4 * c["mu"] + 120
                C_chk, E_chk, Eb_chk, Nt_chk, _, d0_chk = build_centre(F, data, c, cp_chk)
                tv_chk = branch_values(E_chk, c["F2"], c["mu"], Nt_chk, [Eb_chk, [d0_chk]], 4 * kp_chk)
                binf = c["kind"] == "binf"
                cf_set = {" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"]))) for br, FL, val, _ in tv_chk}
                if cf_set == {want_cfg}:
                    matched = (idx, r, c)
                    break
            assert matched is not None, f"Could not match centre {oc}"
            idx, r, c = matched
            used_idx.add(idx)
            tc0 = time.time()
            rec = run_centre(c, F, data, r, want_cfg, rule, pm)
            rec["h"] = pl["h"]
            rec["kind"] = r["kind"]
            rec["centre"] = r["centre"]
            rec["mu"] = r["mu"]
            rec["key"] = f"{pl['h']}|{r['kind']}|{r['centre']}|mu{r['mu']}|d{r['delta_per_point']}"
            rec["elapsed_sec"] = round(time.time() - tc0, 2)
            results.append(rec)

            ob = (r["delta_per_point"] - r["base_gain_per_point"]) * r["geom_points"]
            total_open_before += ob
            total_new += rec["new_units"]
            by_rule[rule] = by_rule.get(rule, 0) + rec["new_units"]
            bc = by_config.setdefault(want_cfg, {"open_before": 0, "proved_new": 0, "open_after": 0})
            bc["open_before"] += ob
            bc["proved_new"] += rec["new_units"]
            bc["open_after"] += rec["open_units"]
            print(
                f"  [{rule:6s}] {want_cfg:16s} deg={len(pl['h'])-1} d={r['delta_per_point']:2d} "
                f"geo={r['geom_points']:2d}: {rec['base_gain_per_point']:2d} -> {rec['gain_per_point']:2d}/{r['delta_per_point']:2d} "
                f"(+{rec['new_units']:3d}, open={rec['open_units']:2d}) [{rec['elapsed_sec']:.1f}s]",
                flush=True,
            )

    elapsed = round(time.time() - t0, 2)
    cert = {
        "task": "Paper 4 genus push: six new all-valuation cluster lemmas on other_122",
        "prime": P,
        "centres_total": len(results),
        "open_before": total_open_before,
        "proved_new": total_new,
        "open_after": total_open_before - total_new,
        "by_rule": by_rule,
        "by_config": by_config,
        "elapsed_sec": elapsed,
        "centres": results,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({elapsed:.1f}s): proved_new={total_new} / {total_open_before} (open_after={total_open_before - total_new}). By rule: {by_rule}", flush=True)
    print(f"Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
