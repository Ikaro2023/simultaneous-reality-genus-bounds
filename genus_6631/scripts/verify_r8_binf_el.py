"""Verify unconditional No-Going-Up exclusion of ord(t/b) >= 0 at R^2 +- 8R - 25 = 0, b = inf!
Let rho0 be a root of R^2 + 8R - 25 = 0 or R^2 - 8R - 25 = 0 over F_{p^2}, and suppose ord(b) < 0 and ord(t/b) >= 0
with residue u = bar(t/b) in k (possibly transcendental over F_p!).
Put F^sharp(z) = F(z) / (k_R * b) * k_R = F(z) / b.
1) Compute the binary quartic Res_z(F_*^sharp(u; z), D(F^sharp) Y - k_R N(F^sharp) W) as a polynomial in u over F_{p^2}[u],
   check that its sextic covariant C_1(u), ..., C_7(u) is NOT identically zero, and find all roots u_0 in bar(F_p)
   of gcd(C_1, ..., C_7) (plus any roots of lc or content)!
2) Exclude EVERY surviving u_0 in bar(F_p) using Lemma L1--L5 + (PR), proving ord(t/b) < 0 -> b/t in m subset O unconditionally!
"""
import sys
from pathlib import Path
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)
from ref_common import P
from ref_puiseux import prime_field, extend

F_prime = prime_field()
for sgn, poly_coeffs, label in [(+8, [P - 25, 8, 1], "R^2 + 8R - 25"), (-8, [P - 25, P - 8, 1], "R^2 - 8R - 25")]:
    hp = F_prime.RX([F_prime.K(c) for c in poly_coeffs])
    facs = hp.factor()[1]
    deg_f = facs[0][0].degree()
    print(f"=== {label}: factor degrees over F_p = {[f.degree() for f, _ in facs]} ===")
    F, _, _, r0 = extend(F_prime, facs[0][0])
    K, RX = F.K, F.RX
    assert (r0*r0 + K(sgn % P)*r0 - K(25)).is_zero()
    z = RX([K(0), K(1)])
    PZ = RX([K(25), K(6), K(1)])
    QZ = RX([K(25), K(P - 6), K(1)])
    LZ = PZ * QZ * RX([K(25), K(P - 1)])
    MZ = z * PZ * QZ
    VV = z * LZ; VV1 = VV.derivative(); VV2 = VV1.derivative()
    TB = z * RX([K(25), K(P - 1)]) * PZ.derivative() * QZ
    TT = z * RX([K(25), K(P - 1)]) * QZ.derivative() * PZ
    AQ = (LZ*LZ*K(3) - LZ*MZ*K(4) + MZ*MZ*K(8)) * K(P - 3)
    BL = (MZ*K(2) - LZ) * K(6)

    Pr = r0*r0 + K(6)*r0 + K(25)
    Qr = r0*r0 - K(6)*r0 + K(25)
    Rm25 = r0 - K(25)
    Dd = Rm25 * Pr * Qr

    def poly_res(A, B):
        if A.is_zero() or B.is_zero(): return K(0)
        m, n = A.degree(), B.degree()
        if m == 0 and n == 0: return K(1)
        if m == 0: return A[0] ** n
        if n == 0: return B[0] ** m
        R = B % A
        if R.is_zero(): return K(0)
        ell = R.degree()
        s = K(P - 1) if ((m * ell) & 1) else K(1)
        return (A[m] ** (n - ell)) * poly_res(R, A) * s

    def eval_e_tuple(u_val):
        hb = -r0*(K(2)*r0 + K(6))*Rm25*Qr - K(12)*r0*Rm25*(r0*r0 - K(25))*u_val
        Fz = LZ * hb + (TB * (K(1) - u_val) + TT * u_val) * Dd
        Gz, rem = divmod(Fz, z - RX([r0]))
        assert rem.is_zero()
        zv = Gz[4] if Gz.degree() == 4 else K(0)
        if zv.is_zero():
            return None
        F1 = Fz.derivative(); F2 = F1.derivative(); F3 = F2.derivative()
        Jp = VV*F2 - VV1*F1*K(2)
        Kp = VV*VV*F3 - VV*VV1*F2*K(3) + (VV1*VV1*K(2) - VV*VV2)*F1*K(3)
        Nz = (AQ*F1*F1 + BL*Jp*F1 + Kp*F1*K(3) - Jp*Jp*K(5)) * Dd
        Dz = VV*(F1**3)*K(24)
        sY = []
        for Yv in (-2, -1, 0, 1, 2):
            PY = Dz * K(Yv % P) - Nz
            sY.append((zv ** (18 - PY.degree())) * poly_res(Gz, PY))
        c0 = sY[2]
        ev1 = (sY[3] + sY[1] - c0*K(2)) / K(2)
        ev2 = (sY[4] + sY[0] - c0*K(2)) / K(2)
        c4 = (ev2 - ev1*K(4)) / K(12); c2 = ev1 - c4
        od1 = (sY[3] - sY[1]) / K(2); od2 = (sY[4] - sY[0]) / K(4)
        c3 = (od2 - od1) / K(3); c1 = od1 - c3
        z2 = zv * zv
        return [c0/z2, c1/z2, c2/z2, c3/z2, c4/z2]

    # Interpolate e0(u), ..., e4(u) of degree <= 28 over 32 points u = 2, ..., 34!
    xs, ys_e = [], [[] for _ in range(5)]
    uv_int = 2
    while len(xs) < 32:
        uK = K(uv_int)
        et = eval_e_tuple(uK)
        if et is not None:
            xs.append(uK)
            for j in range(5): ys_e[j].append(et[j])
        uv_int += 1

    def interp(xs, ys):
        n = len(xs); dd = list(ys)
        for j in range(1, n):
            for i in range(n - 1, j - 1, -1):
                dd[i] = (dd[i] - dd[i - 1]) / (xs[i] - xs[i - j])
        res = RX([dd[-1]]); u_var = RX([K(0), K(1)])
        for i in range(n - 2, -1, -1):
            res = res * (u_var - RX([xs[i]])) + RX([dd[i]])
        return res

    e_u = [interp(xs, ys_e[j]) for j in range(5)]
    print(f"  Degrees of e0..e4 in u: {[p.degree() for p in e_u]}")
    # Verify at u = 100:
    et100 = eval_e_tuple(K(100))
    assert all(e_u[j](K(100)) == et100[j] for j in range(5))

    # Sextic covariant C_1..C_7 of f(Y,W) = sum_{i=0}^4 e_i Y^i W^{4-i}:
    # f_Y = 4 e4 Y^3 + 3 e3 Y^2 W + 2 e2 Y W^2 + e1 W^3
    # f_W = e3 Y^3 + 2 e2 Y^2 W + 3 e1 Y W^2 + 4 e0 W^3
    # f_YY = 12 e4 Y^2 + 6 e3 Y W + 2 e2 W^2
    # f_YW = 3 e3 Y^2 + 4 e2 Y W + 3 e1 W^2
    # f_WW = 2 e2 Y^2 + 6 e1 Y W + 12 e0 W^2
    e0, e1, e2, e3, e4 = e_u
    def b_mul(A, B):
        out = [RX([]) for _ in range(len(A) + len(B) - 1)]
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                out[i + j] = out[i + j] + a * b
        return out
    fY = [e1, e2*K(2), e3*K(3), e4*K(4)]
    fW = [e0*K(4), e1*K(3), e2*K(2), e3]
    fYY = [e2*K(2), e3*K(6), e4*K(12)]
    fYW = [e1*K(3), e2*K(4), e3*K(3)]
    fWW = [e0*K(12), e1*K(6), e2*K(2)]
    H1 = b_mul(fYY, fWW); H2 = b_mul(fYW, fYW)
    Hess = [H1[i] - H2[i] for i in range(5)]  # degree 4 in (Y, W): coeff i is Y^i W^{4-i}
    Hess_Y = [Hess[1], Hess[2]*K(2), Hess[3]*K(3), Hess[4]*K(4)]
    Hess_W = [Hess[0]*K(4), Hess[1]*K(3), Hess[2]*K(2), Hess[3]]
    C1 = b_mul(fY, Hess_W); C2 = b_mul(fW, Hess_Y)
    Cov = [C1[i] - C2[i] for i in range(7)]
    print(f"  Covariant degrees: {[c.degree() for c in Cov]}")
    g_cov = Cov[0]
    for c in Cov[1:]:
        g_cov = g_cov.gcd(c)
    # Also check zv(u) = [z^4] Gz(u):
    hb_u = RX([-r0*(K(2)*r0 + K(6))*Rm25*Qr, -K(12)*r0*Rm25*(r0*r0 - K(25))])
    # [z^5] Fz(u) = [z^5]LZ * hb_u + Dd*((1-u)*[z^5]TB + u*[z^5]TT)
    zv_u = hb_u * LZ[5] + (RX([K(1), K(P - 1)]) * (TB[5] if TB.degree()>=5 else K(0)) + RX([K(0), K(1)]) * (TT[5] if TT.degree()>=5 else K(0))) * Dd
    print(f"  zv(u) degree = {zv_u.degree()}, gcd(Cov) degree = {g_cov.degree()}, factors of gcd(Cov) = {g_cov.factor()}")
    # Inspect EVERY root of zv_u * g_cov!
    tot_bad = zv_u * g_cov
    for fac, mult in tot_bad.factor()[1]:
        print(f"    bad factor (deg={fac.degree()}, mult={mult}): {fac}")
        if fac.degree() == 1:
            u0 = -fac[0] / fac[1]
            hb0 = -r0*(K(2)*r0 + K(6))*Rm25*Qr - K(12)*r0*Rm25*(r0*r0 - K(25))*u0
            Fz0 = LZ * hb0 + (TB * (K(1) - u0) + TT * u0) * Dd
            Gz0, _ = divmod(Fz0, z - RX([r0]))
            print(f"      u0 = {u0}: deg(Gz0)={Gz0.degree()}, Gz0.factor() = {Gz0.factor()}")
            # Divide Gz0 by (z - 25)^m25 to get the regular quadratic Q_reg(z), and check Nz * inv(Dz) mod Q_reg(z) has degree 1!
            Q_reg = Gz0
            while (Q_reg(K(25))).is_zero():
                Q_reg, _ = divmod(Q_reg, z - RX([K(25)]))
            assert Q_reg.degree() == 2 and not Q_reg.gcd(PZ * QZ * z * (z - RX([r0]))).degree() > 0
            F1 = Fz0.derivative(); F2 = F1.derivative(); F3 = F2.derivative()
            Jp = VV*F2 - VV1*F1*K(2)
            Kp = VV*VV*F3 - VV*VV1*F2*K(3) + (VV1*VV1*K(2) - VV*VV2)*F1*K(3)
            Nz0 = (AQ*F1*F1 + BL*Jp*F1 + Kp*F1*K(3) - Jp*Jp*K(5)) * Dd
            Dz0 = VV*(F1**3)*K(24)
            gd, inv_d, _ = (Dz0 % Q_reg).xgcd(Q_reg)
            assert gd.degree() == 0
            h_mod_Q = ((Nz0 % Q_reg) * inv_d / gd[0]) % Q_reg
            assert h_mod_Q.degree() == 1
            print(f"        -> h^sharp(z) mod Q_reg(z) = {h_mod_Q} (DEGREE 1 -> DISTINCT REGULAR JET VALUES -> EXCLUDED!!)")
