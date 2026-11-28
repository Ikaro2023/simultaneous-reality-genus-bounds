"""Element constructions of the stationary-quartic invariants at a centre."""
import sys
sys.dont_write_bytecode = True
import sympy as sp
from math import comb
from p4_common import P
from p4_lemmas import fstar_symbolic, taylor, R as R_, b as B_, t as T_
_F, FS, _phi, _alpha = fstar_symbolic()
TRIP = []
for fi in FS:
    ex = sp.expand(fi)
    TRIP.append([[int(c) % P for c in reversed(sp.Poly(e, R_).all_coeffs())] for e in
                 (ex.coeff(B_, 0).coeff(T_, 0), ex.coeff(B_, 1), ex.coeff(T_, 1))])

def r_series(C, r0, coeffs):
    K = C.K
    cs = [K(c) for c in coeffs]
    sh = taylor(cs, r0, K, len(cs))
    return C.RX(sh)

def f_elements(C, r0, b0, t_el, binf):
    """[f0, f1, f2, f3, zeta] as elements (divided by b at a b = inf centre, where t_el = t/b)."""
    out = []
    for A, Bc, Cc in TRIP:
        A_, B_s, C_s = (C.series(r_series(C, r0, L)) for L in (A, Bc, Cc))
        if binf:
            e = C.add(C.mul(A_, C.y_el()), B_s)          # A/b + B  (y = 1/b)
        else:
            e = C.add(A_, C.mul(B_s, C.add(C.const(b0), C.y_el())))
        out.append(C.add(e, C.mul(C_s, t_el)))
    return out

def translate(C, f, tau, c_el):
    """coefficients of F_*(z + c) and tau_c = tau + c f3 + 2 zeta c^2."""
    pw = [C.const(C.K(1))]
    for _ in range(4):
        pw.append(C.mul(pw[-1], c_el))
    g = []
    for k in range(5):
        acc = C.const(C.K(0))
        for i in range(k, 5):
            acc = C.add(acc, C.scal(C.mul(f[i], pw[i - k]), C.K(comb(i, k))))
        g.append(acc)
    tc = C.add(C.add(tau, C.mul(c_el, f[3])), C.scal(C.mul(f[4], pw[2]), C.K(2)))
    return g, tc

def vartheta(C, g, tc, pole_bound):
    num = C.add(C.sub(C.mul(tc, tc), C.mul(g[2], tc)), C.mul(g[3], g[1]))
    return C.div(num, C.mul(g[4], g[0]), pole_bound)
