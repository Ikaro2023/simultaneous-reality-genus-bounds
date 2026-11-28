"""Probe: certified span gains of candidate generators at an open centre (diagnostic driver).
usage: python -B t5_T2_probe.py <h0> <h1> ... -- GA w wth Y Z"""
import sys, json, time
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
from p4_places import *
from p4_alg import span_gain_lazy
from p4_gens import f_elements
from p4_inspect import branch_orders, orders_nonneg
from t5_gens import r_cluster_gens

args = sys.argv[1:]
k = args.index("--")
hpre = [int(x) for x in args[:k]]
which = args[k + 1:]
bs = json.load(open(str(Path(__file__).resolve().parent / "lib" / "base_sweep.json")))
pl = [x for x in bs if x["h"] and x["h"][:len(hpre)] == hpre][0]
prec = WID
F, data, cs = enumerate_centres(pl["h"], prec)
for c, r in zip(cs, pl["centres"]):
    if r["base_gain_per_point"] >= r["delta_per_point"]:
        continue
    d0c = r["delta_per_point"]
    kp = 2 * d0c + 2
    cp = 10 * d0c + 4 * c["mu"] + 200
    t0 = time.time()
    C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
    te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
    f = f_elements(C, c["r0"], c["beta"], te, c["kind"] == "binf")
    gens, g = r_cluster_gens(C, f, se, c["r0"], kp, which)
    for nm, x in gens.items():
        bo = branch_orders(C, x, E_sh, c["mu"], 4 * kp)
        print("  ", nm, "pole", x[0], "branch orders", bo, flush=True)
    base = span_gain_lazy(C, [te, se], d0c, kp)
    full = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
    print(pl["h"][:2], c["kind"], c["mu"], "delta", d0c, "base", base, "-> with", which, full, f"{time.time()-t0:.0f}s", flush=True)
