"""Diagnostic (not credited): special-branch orders of invariant monomials and span gains.
usage: python -B t5_T2_probe2.py <h0> <h1> ... -- name=expr ...
 expr is a product of atoms with integer exponents, e.g.  X1=Fd^3*S*Pr^-1  (atoms: S Pr Fd tb g0R g1R g2R zeta)
"""
import sys, json, time, re
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
from p4_places import *
from p4_alg import span_gain_lazy
from p4_gens import f_elements, translate
from p4_inspect import branch_orders, orders_nonneg
from t5_gens import pair_invariants

args = sys.argv[1:]
k = args.index("--")
hpre = [int(x) for x in args[:k]]
specs = args[k + 1:]
bs = json.load(open(str(Path(__file__).resolve().parent / "lib" / "base_sweep.json")))
pl = [x for x in bs if x["h"] and x["h"][:len(hpre)] == hpre][0]
F, data, cs = enumerate_centres(pl["h"], WID)
for c, r in zip(cs, pl["centres"]):
    if r["base_gain_per_point"] >= r["delta_per_point"]:
        continue
    d0c = r["delta_per_point"]; kp = 2 * d0c + 2; cp = 12 * d0c + 4 * c["mu"] + 300
    t0 = time.time()
    C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
    te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
    f = f_elements(C, c["r0"], c["beta"], te, c["kind"] == "binf")
    atoms = pair_invariants(C, f, se, kp)
    g, tc = translate(C, f, se, C.add(C.const(c["r0"]), C.u_pow(1)))
    atoms.update({"g0R": g[0], "g1R": g[1], "g2R": g[2], "zeta": f[4]})
    for nm, x in atoms.items():
        print("  atom", nm, "orders", branch_orders(C, x, E_sh, c["mu"], 4 * kp), flush=True)
    gens = {}
    for sp_ in specs:
        nm, ex = sp_.split("=")
        num, den_ = C.const(C.K(1)), C.const(C.K(1))
        for at, e in re.findall(r"([A-Za-z0-9]+)\^?(-?\d+)?", ex):
            e = int(e) if e else 1
            for _ in range(abs(e)):
                if e > 0: num = C.mul(num, atoms[at])
                else: den_ = C.mul(den_, atoms[at])
        x = C.div(num, den_, 4 * kp)
        bo = branch_orders(C, x, E_sh, c["mu"], 4 * kp)
        print("  gen", nm, "pole", x[0], "orders", bo, flush=True)
        if orders_nonneg(bo):
            gens[nm] = x
    full = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
    print(pl["h"][:2], c["kind"], c["mu"], "delta", d0c, "base", r["base_gain_per_point"], "-> with", list(gens), full, f"{time.time()-t0:.0f}s", flush=True)
