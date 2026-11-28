"""Exact identity for a regular triple cluster (used for the R^3 configuration).
Phi' = (z - y1)(z - y2)(z - y3) B(z);  at y1 put xa = y1 - y2, xb = y1 - y3, D = xa*xb.
Then  24 B^3 D^3 h(y1) = B^2 * q2(xa, xb) + Theta,  q2 = -20 xa^2 - 22 xa xb - 20 xb^2,
with every monomial of Theta of total degree >= 3 in (xa, xb) and coefficients in
Z[B, B', B'', B''', a, a'] (a = A'/A at y1), i.e. integral at a regular point."""
import sys
sys.dont_write_bytecode = True
import sympy as sp

def certify():
    z, y1, xa, xb = sp.symbols("z y1 xa xb")
    B0, B1, B2, B3, a0, a1 = sp.symbols("B0 B1 B2 B3 a0 a1")
    w = z - y1
    Bz = B0 + B1*w + B2*w**2/2 + B3*w**3/6
    phi = w*(w + xa)*(w + xb)*Bz            # z - y2 = w + xa, z - y3 = w + xb
    d = [sp.diff(phi, z, k).subs(z, y1) for k in range(1, 5)]
    Ph2, Ph3, Ph4 = sp.expand(d[1 - 1 + 1 - 1 + 0]) if False else (sp.expand(d[0]), sp.expand(d[1]), sp.expand(d[2]))
    # careful: Phi_j = Phi^{(j)} with Phi_1 = Phi' = phi, so Phi_2 = phi', Phi_3 = phi'', Phi_4 = phi'''
    App = a1 + a0**2
    lhs = sp.expand(-12*App*Ph2**2 + 12*a0*Ph3*Ph2 + 3*Ph4*Ph2 - 5*Ph3**2)   # = 24 Phi_2^3 h
    assert sp.expand(Ph2 - B0*xa*xb) == 0
    q2 = -20*xa**2 - 22*xa*xb - 20*xb**2
    Theta = sp.expand(lhs - B0**2*q2)
    pT = sp.Poly(Theta, xa, xb)
    mind = min(sum(m) for m in pT.monoms())
    assert mind >= 3, mind
    assert all(c.is_polynomial(B0, B1, B2, B3, a0, a1) for c in pT.coeffs())
    # impossibility of integral jets at both z1 and z2 at equal depth:
    # rho1 = a/(a-b), rho2 = b/(b-a) = 1 - rho1 would both be roots of 10x^2 + 11x + 10
    x = sp.symbols("x")
    r = sp.resultant(10*x**2 + 11*x + 10, 10*(1 - x)**2 + 11*(1 - x) + 10, x)
    return {"Phi2": "B0*xa*xb", "q2": str(q2), "Theta_min_degree": int(mind),
            "Res(10x^2+11x+10, same at 1-x)": int(r), "res_unit_mod_p": int(r) % 1000003 != 0}

if __name__ == "__main__":
    print(certify())
