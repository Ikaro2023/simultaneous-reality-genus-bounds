#!/usr/bin/env python3
"""Fast valuation check on PQ^k strata in other_122 (282 open units)."""
import json
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"))
import flint
flint.ctx.threads = 1
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_gens import f_elements, translate
from p4_inspect import branch_orders, reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import pair_invariants

cert = json.load(open(str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib" / "p4_06_certificate.json")))
bs = json.load(open(str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib" / "base_sweep.json")))
by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

for cfg_str in ["PQ^1 PQ^2 R^2", "PQ^1 PQ^1 R^3", "PQ^1 PQ^3 R^1", "PQ^2 PQ^2 R^1 | PQ^2(d2) R^1"]:
    oc = [x for x in cert["open_centres_other122"] if " | ".join(x["configs"]) == cfg_str][0]
    pl = by_h[tuple(oc["h"])]
    F, data, cs = enumerate_centres(pl["h"], WID)
    for idx, r in enumerate(pl["centres"]):
        c = cs[idx]
        if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
            continue
        d0c = r["delta_per_point"]
        kp = d0c + 8
        cp = 3 * d0c + 4 * c["mu"] + 80
        binf = c["kind"] == "binf"
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
        tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], 120)
        strs = sorted({" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"]))) for br, FL, val, _ in tv})
        if " | ".join(strs) != cfg_str:
            continue
        f = f_elements(C, c["r0"], c["beta"], te, binf)
        gR, _ = translate(C, f, se, C.add(C.const(c["r0"]), C.u_pow(1)))
        pi = pair_invariants(C, f, se, kp)
        b_el = C.add(C.const(c["beta"]), C.y_el()) if not binf else C.const(C.K(1))
        s_el = C.sub(b_el, te)
        print(f"\n=== {cfg_str} (h={oc['h']}, mu={c['mu']}, d={d0c}, base={r['base_gain_per_point']}) ===", flush=True)
        for nm, el in [("t", te), ("s=b-t", s_el), ("gR0", gR[0]), ("gR1", gR[1]), ("gR2", gR[2]),
                       ("Fd", pi["Fd"]), ("Pr", pi["Pr"]), ("S", pi["S"]), ("tb", pi["tb"])]:
            print(f"  {nm:6s}: {branch_orders(C, el, E_sh, c['mu'], 120)}", flush=True)
        break
