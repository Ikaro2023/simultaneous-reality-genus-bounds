"""Symbolic and finite-field certificates for the integrality lemmas of P4-06.

Lemma T (t-dominant regime exclusion).  Let v be a rank-one valuation of Qbar(C)
centred at a closed point above a base place r0 (finite, or R = inf with s = 1/R), with
v(p) > 0, v(R - r0) > 0 (resp. v(s) > 0).  If v(t) < min(0, v(b)) then, dividing the
stationary function by t (the dominant weight; varsigma = t), the reduced quartic of
F_* is  G1(r0, z) = [t]F_*  (resp. lim s^4 [t]F_*), and the reduced scaled phase is
phi = d(Phi')/dt = 12(z^2-25)/(P Q) + c(r0)/z,  c(R) = -12R(R^2-25)/(P(R)Q(R)).
Every root of the reduced quartic is classified by Lemma 3.2 (L1-L3) of the paper:
  * regular simple root      -> h^# integral, residue computed by (L1),
  * simple root at a pole with zero reduced residue and psi(z0) != 0
                             -> h^# NON-integral by (L3) (6g^2+6g+1 = 1 or -1/2),
  * regular double root      -> two non-integral, mutually different jets (L2).
If none of the three 2+2 partitions is compatible with h(z1)=h(z2), h(z3)=h(z4),
the regime is impossible, i.e. v(t) >= min(0, v(b)) for every such v:
t is integral at every finite-b centre, t/b at every b = inf centre (and the same
for tau_sigma, resp. s^4 tau_sigma at R = inf, via the monic Ferrari cubic).
"""
import sys
sys.dont_write_bytecode = True
import sympy as sp
from flint import fq_default_ctx, fq_default_poly_ctx
from p4_common import P

z, R, b, t, s = sp.symbols("z R b t s")
Pz = z**2 + 6*z + 25
Qz = z**2 - 6*z + 25
PR = Pz.subs(z, R)
QR = Qz.subs(z, R)


def fstar_symbolic():
    alpha = R/(R - 25) - (b - t)*R*sp.diff(PR, R)/PR - t*R*sp.diff(QR, R)/QR
    phi1 = alpha/z + (b - t)*sp.diff(Pz, z)/Pz + t*sp.diff(Qz, z)/Qz + 1/(25 - z)
    kR = (R - 25)*PR*QR
    Om = z*Pz*Qz*(25 - z)
    F = sp.cancel(sp.together(kR*Om*phi1))
    Fp = sp.Poly(sp.expand(F), z, R, b, t)
    assert all(c.is_integer for c in Fp.coeffs()), "F not in Z[z,R,b,t]"
    q, r = sp.div(sp.Poly(sp.expand(F), z), sp.Poly(z - R, z))
    assert r.is_zero
    Fs = sp.Poly(q.as_expr(), z)
    assert Fs.degree() == 4
    f = [sp.expand(Fs.coeff_monomial(z**i)) for i in range(5)]   # f0..f3, zeta=f[4]
    for fi in f:
        pi = sp.Poly(fi, R, b, t)
        assert all(c.is_integer for c in pi.coeffs())
        assert sp.Poly(fi, R).degree() <= 4
        assert sp.Poly(fi, b, t).total_degree() <= 1, "f_i not affine in (b,t)"
    return F, f, phi1, alpha


def certify_symbolic():
    cert = {}
    F, f, phi1, alpha = fstar_symbolic()
    Fs = sum(f[i]*z**i for i in range(5))
    G1 = sp.expand(sp.diff(Fs, t))
    G1_paper = 12*(R - 25)*(z - 25)*(R*z + 25)*((R**2 - 25)*z**2 - 64*R*z - 25*R**2 + 625)
    assert sp.expand(G1 - G1_paper) == 0
    cert["G1_equals_paper_formula"] = True
    # phi = d Phi'/dt
    phit = sp.cancel(sp.diff(phi1, t))
    cR = -12*R*(R**2 - 25)/(PR*QR)
    assert sp.cancel(phit - (12*(z**2 - 25)/(Pz*Qz) + cR/z)) == 0
    cert["phi_t_formula"] = "12(z^2-25)/(P(z)Q(z)) - 12R(R^2-25)/(P(R)Q(R) z)"
    # identity: numerator of phi_t vanishes at z = R
    assert sp.cancel((12*(z**2 - 25)/(Pz*Qz) + cR/z).subs(z, R)) == 0
    # s-scaling at R = inf: s^4 f_i in Z[s,b,t]
    ft = [sp.expand(sp.cancel(s**4*fi.subs(R, 1/s))) for fi in f]
    for x in ft:
        px = sp.Poly(x, s, b, t)
        assert all(c.is_integer for c in px.coeffs())
    Ginf = sp.expand(sum(sp.diff(ft[i], t).subs(s, 0)*z**i for i in range(5)))
    assert sp.expand(Ginf - (-12*z*(z - 25)*(z**2 - 25))) == 0 or sp.expand(Ginf - 12*z*(z - 25)*(z**2 - 25)) == 0
    cert["Rinf_t_dominant_quartic"] = str(sp.factor(Ginf))
    # zeta at R = inf: s^4 zeta |_{s=0}
    zt0 = sp.factor(ft[4].subs(s, 0))
    cert["Rinf_s4zeta_at_s0"] = str(zt0)
    # expansion of Phi' at z = inf, at s = 0 (alpha -> 1 - 2b)
    a0 = sp.limit(alpha.subs(R, 1/s), s, 0)
    assert sp.expand(a0 - (1 - 2*b)) == 0
    w = sp.symbols("w")
    ph0 = (a0/z + (b - t)*sp.diff(Pz, z)/Pz + t*sp.diff(Qz, z)/Qz + 1/(25 - z)).subs(z, 1/w)
    ser = sp.series(ph0, w, 0, 6).removeO()
    cks = [sp.expand(ser.coeff(w, k)) for k in range(6)]
    cert["Rinf_Phi_expansion_at_zinf"] = {f"c{k}": str(cks[k]) for k in range(1, 6)}
    assert cks[0] == 0 and sp.expand(cks[1]) == 0
    t0 = sp.solve(cks[2], t)[0]
    b0 = sp.solve(cks[3].subs(t, t0), b)[0]
    c4 = sp.nsimplify(cks[4].subs(t, t0).subs(b, b0))
    cert["Rinf_triple_cluster"] = {"t0": str(t0), "b0": str(b0), "b0_mod_p": int(sp.Rational(b0).p * pow(int(sp.Rational(b0).q), -1, P) % P),
                                   "c4_at_centre": str(c4)}
    assert sp.Rational(c4).p % P != 0
    # expansion of Phi' at z = 0 at R = 0 (alpha -> 0)
    a00 = sp.simplify(alpha.subs(R, 0))
    assert a00 == 0
    ph00 = (b - t)*sp.diff(Pz, z)/Pz + t*sp.diff(Qz, z)/Qz + 1/(25 - z)
    ser0 = sp.series(ph00, z, 0, 5).removeO()
    dks = [sp.expand(ser0.coeff(z, k)) for k in range(5)]
    t00 = sp.solve(dks[0], t)[0]
    b00 = sp.solve(dks[1].subs(t, t00), b)[0]
    d2 = sp.nsimplify(dks[2].subs(t, t00).subs(b, b00))
    cert["R0_triple_cluster"] = {"t0": str(t00), "b0": str(b00), "b0_mod_p": int(sp.Rational(b00).p * pow(int(sp.Rational(b00).q), -1, P) % P),
                                 "d2_at_centre": str(d2)}
    assert sp.Rational(d2).p % P != 0
    return cert, f, ft


# ---------------- finite-field jet machinery ----------------

def taylor(poly_coeffs, z0, K, n):
    """coefficients of p(z0 + w) mod w^n, p given by ascending list of field elements."""
    c = list(poly_coeffs)
    m = len(c) - 1
    for i in range(min(m, n)):
        for j in range(m - 1, i - 1, -1):
            c[j] = c[j] + c[j + 1] * z0
    return (c + [K(0)] * n)[:n]


def ser_div(a, d, K, n):
    inv0 = K(1) / d[0]
    out = []
    for k in range(n):
        acc = a[k]
        for i in range(1, k + 1):
            acc = acc - d[i] * out[k - i]
        out.append(acc * inv0)
    return out


def jet_residue(N, D, z0, K):
    """(L1) residue of h^# at a simple zero z0 of phi = N/D (A = 1/(sqrt z (25 - z)))."""
    ph = ser_div(taylor(N, z0, K, 4), taylor(D, z0, K, 4), K, 4)
    assert ph[0].is_zero() and not ph[1].is_zero(), "not a simple regular zero"
    F2, F3, F4 = ph[1], 2*ph[2], 6*ph[3]
    # A'/A = -1/(2z) - 1/(z - 25)
    aN = [K(25), K(-3)]          # numerator of A'/A over z(z-25):  -(z-25)/2 - z  -> times 2: -(z-25) - 2z = -3z + 25
    aD = [K(0), K(-50), K(2)]    # 2 z (z - 25)
    a = ser_div(taylor(aN, z0, K, 2), taylor(aD, z0, K, 2), K, 2)
    App = a[1] + a[0]*a[0]       # A''/A = (A'/A)' + (A'/A)^2
    return -App/(2*F2) + (a[0]*F3/2 + F4/8)/(F2*F2) - 5*F3*F3/(24*F2*F2*F2)


def polymul(A, B, K):
    out = [K(0)] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            out[i + j] = out[i + j] + x*y
    return out


def polyadd(A, B, K):
    n = max(len(A), len(B))
    return [(A[i] if i < len(A) else K(0)) + (B[i] if i < len(B) else K(0)) for i in range(n)]


def evalp(A, x, K):
    acc = K(0)
    for c in reversed(A):
        acc = acc*x + c
    return acc


def regime_exclusion(K, r0):
    """Lemma T at base value r0 in K (r0 = None means R = inf).  Returns a record; 'excluded' True
    iff every 2+2 partition is incompatible."""
    RX = fq_default_poly_ctx(K)
    k = lambda v: K(v % P)
    Pzl, Qzl = [k(25), k(6), k(1)], [k(25), k(-6), k(1)]
    PQ = polymul(Pzl, Qzl, K)
    if r0 is None:
        c = K(0)
        G = [k(0), k(-12*625 % P), k(0), k(12*(-(-25)) % P) if False else k(0), k(0)]
        # -12 z (z-25)(z^2-25) = -12 (z^4 - 25 z^3 - 25 z^2 + 625 z)
        G = [k(0), k(-12*625), k(12*25), k(12*25), k(-12)]
    else:
        PR_ = r0*r0 + K(6)*r0 + K(25)
        QR_ = r0*r0 - K(6)*r0 + K(25)
        assert not (PR_*QR_).is_zero()
        c = K(-12)*r0*(r0*r0 - K(25))/(PR_*QR_)
        quad = [K(-25)*r0*r0 + K(625), K(-64)*r0, r0*r0 - K(25)]
        G = polymul(polymul(polymul([K(12)*(r0 - K(25))], [k(-25), k(1)], K), [K(25), r0], K), quad, K)
    # phi = [12 z (z^2-25) + c P Q] / (z P Q)
    Nphi = polyadd(polymul([k(0), k(-300), k(0), k(12)], [k(1)], K), [c*x for x in PQ], K)
    Dphi = polymul([k(0), k(1)], PQ, K)
    while len(G) > 1 and G[-1].is_zero():
        G = G[:-1]
    degG = len(G) - 1
    assert degG >= 1
    Gp = RX(G)
    roots = []
    for fac, mult in Gp.factor()[1]:
        assert fac.degree() == 1, "non-split root (not needed for the places treated here)"
        roots.append((-fac[0]/fac[1], mult))
    n_inf = 4 - degG
    labels = []      # each: ('I', residue) | ('NI', why) | ('L2', id) | ('U', why)
    for z0, m in roots:
        is_pole = z0.is_zero() or z0 == K(25) or evalp(PQ, z0, K).is_zero()
        if is_pole:
            if m != 1:
                labels += [("U", f"multiple root at pole {z0}")] * m
                continue
            if z0.is_zero():
                # reduced residue of phi at 0 is c; psi(0) = 12*(-25)/625
                ok = c.is_zero()
                labels.append(("NI", "L3 at z=0, gamma=-1/2") if ok else ("U", "nonzero residue at 0"))
            elif z0 == K(25):
                # phi regular at 25 with phi(25) != 0 ; residue of Phi^# at 25 is -1/t -> 0
                ok = not evalp(Dphi, z0, K).is_zero() and not evalp(Nphi, z0, K).is_zero()
                labels.append(("NI", "L3 at z=25, gamma=-1") if ok else ("U", "psi(25)=0"))
            else:
                labels.append(("U", "root at P/Q pole"))
            continue
        if m == 1 and r0 is not None and z0 == r0:
            # the root collides with the singleton R: regular double zero of phi -> (L2): non-integral
            ph = ser_div(taylor(Nphi, z0, K, 3), taylor(Dphi, z0, K, 3), K, 3)
            ok = ph[0].is_zero() and ph[1].is_zero() and not ph[2].is_zero()
            labels.append(("NI", "L2 collision with singleton R") if ok else ("U", "collision with R"))
        elif m == 1:
            labels.append(("I", jet_residue(Nphi, Dphi, z0, K)))
        elif m == 2:
            ph = ser_div(taylor(Nphi, z0, K, 3), taylor(Dphi, z0, K, 3), K, 3)
            assert ph[0].is_zero() and ph[1].is_zero()
            labels += [("L2", str(z0)) if not ph[2].is_zero() else ("U", "triple")] * 2
        else:
            labels += [("U", "high multiplicity")] * m
    if n_inf == 1:
        # phi ~ kappa / z^2 at infinity with zero residue  <=>  deg Nphi <= deg Dphi - 2
        Nn = list(Nphi)
        while len(Nn) > 1 and Nn[-1].is_zero():
            Nn = Nn[:-1]
        ok = (len(Nn) - 1) == (len(Dphi) - 1) - 2
        labels.append(("NI", "L3 at z=inf, gamma=-1/2") if ok else ("U", "inf"))
    elif n_inf > 1:
        labels += [("U", "cluster at inf")] * n_inf
    assert len(labels) == 4

    def compatible(x, y):
        if x[0] == "U" or y[0] == "U":
            return True
        if x[0] == "I" and y[0] == "I":
            return x[1] == y[1]
        if (x[0] == "I") != (y[0] == "I"):
            return False
        if x[0] == "L2" and y[0] == "L2" and x[1] == y[1]:
            return False
        return True
    parts = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    comp = [compatible(labels[a], labels[b]) and compatible(labels[c_], labels[d]) for (a, b), (c_, d) in parts]
    return {"roots": [str(z0) + "^" + str(m) for z0, m in roots] + ["inf"] * n_inf,
            "labels": [(l[0], str(l[1])) for l in labels],
            "partitions_compatible": comp, "excluded": not any(comp)}


def certify_regimes():
    Fp = fq_default_ctx(P, 1)
    out = {}
    out["R=inf"] = regime_exclusion(Fp, None)
    out["R=0"] = regime_exclusion(Fp, Fp(0))
    out["R=5"] = regime_exclusion(Fp, Fp(5))
    out["R=-5"] = regime_exclusion(Fp, Fp(P - 5))
    for name, h in (("R^2+8R-25", [P - 25, 8, 1]), ("R^2-8R-25", [P - 25, P - 8, 1])):
        from flint import fmpz_mod_poly_ctx, fmpz_mod_ctx
        K2 = fq_default_ctx(P, modulus=fmpz_mod_poly_ctx(fmpz_mod_ctx(P))(h))
        out[name] = regime_exclusion(K2, K2.gen())
    return out


if __name__ == "__main__":
    import json
    c, f, ft = certify_symbolic()
    print(json.dumps(c, indent=1))
    print(json.dumps(certify_regimes(), indent=1))
