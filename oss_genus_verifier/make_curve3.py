#!/usr/bin/env python3
"""Deterministic construction of the degree-7 test curve C3 with
   * an ordinary quadruple point at the origin (tangent cone x*y*(x-y)*(x+2y)),
   * an ordinary cusp at P=(1,0) with tangent line y = x-1: in local coordinates x=1+u, y=u+v
     the germ g(u,v) has g=g_u=g_v=g_uu=g_uv=0 (linear conditions), g_vv != 0, g_uuu != 0,
   * the smooth rational witness point Q=(2,1) on the curve.
All remaining coefficients (degrees 5,6,7) are a seeded random rational solution of these LINEAR
conditions.  The result is only a *candidate*: test_new_curves.py re-derives every claim from scratch."""
import random, sys
import sympy as sp
from compute_exact_genus import genus_report, Unsupported

x, y = sp.symbols("x y")
f4 = x * y * (x - y) * (x + 2 * y)
mons = [(i, d - i) for d in (5, 6, 7) for i in range(d + 1)]
cs = sp.symbols("c0:%d" % len(mons))
f = f4 + sum(c * x**i * y**j for c, (i, j) in zip(cs, mons))
u, v = sp.symbols("u v")
# local coordinates at P=(1,0): x = 1+u, y = u+v  (cusp tangent direction = (1,1), i.e. the line y = x-1)
gl = sp.expand(f.subs({x: 1 + u, y: u + v}, simultaneous=True))
D = lambda a, b: sp.diff(gl, u, a, v, b).subs({u: 0, v: 0}) if (a or b) else gl.subs({u: 0, v: 0})
conds = [D(0, 0), D(1, 0), D(0, 1), D(2, 0), D(1, 1), f.subs({x: 2, y: 1})]
sol = sp.solve(conds, cs, dict=True)[0]
free = [c for c in cs if c not in sol]

def build(seed):
    rng = random.Random(seed)
    vals = {c: rng.randint(-3, 3) for c in free}
    fe = sp.expand(f.subs(sol).subs(vals))
    den = sp.ilcm(*[sp.Rational(c).q for c in sp.Poly(fe, x, y).coeffs()])
    return sp.expand(fe * den)

if __name__ == "__main__":
    for seed in range(1, 400):
        fe = build(seed)
        try:
            if sp.Poly(fe, x, y).total_degree() != 7:
                continue
            g_ = sp.expand(fe.subs({x: 1 + u, y: u + v}, simultaneous=True))
            if sp.diff(g_, v, 2).subs({u: 0, v: 0}) == 0 or sp.diff(g_, u, 3).subs({u: 0, v: 0}) == 0:
                continue
            r = genus_report(fe, (2, 1), "C3")
        except Unsupported as ex:
            continue
        except Exception as ex:
            continue
        deltas = sorted(l["delta"] for l in r["route_A"]["local"])
        if r["all_agree"] and deltas == [1, 6] and r["genus_A"] == 8:
            print("seed", seed)
            print("f =", fe)
            print("deltas", [(l["point"], l["delta"], l["mult_seq"]) for l in r["route_A"]["local"]])
            sys.exit(0)
    print("no seed found")
