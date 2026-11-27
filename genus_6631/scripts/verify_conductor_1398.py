#!/usr/bin/env python3
"""Full 1,398-slice deterministic certification of Lemma 3.1 Eq. (eq:conductor):
    bar(t)         = N_t^red / (D_0 * (E_p)_b)
    bar(tau_sigma) = N_sigma^red / (D_0 * (E_p)_b)
in F_p(E_p) (p = 1,000,003), using only shipped release artifacts (no env vars).

Mathematical certification structure (saturating the R-degree bounds 1393 and 1397
of the Lagrange interpolants ell*t*E_b and ell*tau_sigma*E_b):
  1. Verifies exact degrees: deg_R(ell_bar) = 234, D_0 | ell_bar with deg_R(Q_ell) = 222,
     deg_R(Q_ell * N_t^red) = 1390 <= 1393, deg_R(Q_ell * N_sigma^red) = 1394 <= 1397,
     and deg_b(N_t^red), deg_b(N_sigma^red) <= 268.
  2. Selects the first 1,398 admissible integer slices r >= 30 where ell_bar(r) != 0,
     D_0(r) != 0, k_R(r) != 0, deg_b E_p(r, b) = 269, and E_p(r, b) is squarefree.
  3. On EVERY admissible slice r, factors E_p(r, b) = c_r * prod_m q_{r,m}(b) into
     distinct monic irreducibles over F_p (CRT isomorphism F_p[b]/(E_p(r,b)) ~= prod_m K_{r,m},
     so every calculation occurs inside a field K_{r,m} = F_p[b]/(q_{r,m}(b)) with zero
     zero-divisor divisions):
       (a) Computes t_cand = N_t^red/(D_0*E_b) and tau_cand = N_sigma^red/(D_0*E_b) in K_{r,m}.
       (b) Constructs Sigma_hat_1(r, b, t) and Sigma_hat_2(r, b, t) in K_{r,m}[t] directly
           from F, N, D via 32-point exact interpolation in t (asserting deg_t r_i <= 30,
           exact divisibility by zeta^2 and Lambda^5, deg_t Sigma_hat_1 = 41, and
           [t^41] Sigma_hat_1 = ell_bar(r) != 0).
       (c) Asserts exact Euclidean gcd in K_{r,m}[t]:
               gcd(Sigma_hat_1, Sigma_hat_2) == (t - t_cand)^2,
           uniquely identifying bar(t) = t_cand on every sheet over r.
       (d) At t = t_cand, verifies zeta != 0, Disc_z(F_*) != 0, det(M_D) != 0,
           M_h^2 - s_1 M_h + s_2 I = 0 with s_1 = Tr(M_h)/2, s_2 = (Tr(M_h)^2 - 2 Tr(M_h^2))/8,
           and disc_H = s_1^2 - 4 s_2 != 0 (distinct 2+2 eigenvalues H_1 != H_2),
           F_fer(tau_cand) = 0 with F_fer'(tau_cand) != 0, AND the exact spectral-projector
           trace identity
               tau_cand == (zeta/4) * (Tr(M_z)^2 - Tr(M_z^2) + (Tr(D M_z)^2 - Tr((D M_z)^2))/disc_H),
           where D = 2 M_h - s_1 I, uniquely identifying bar(tau_sigma) = tau_cand on every sheet.
  4. Across 1,398 distinct slices (> max(1393, 1397)), equality mod E_p(r, b) forces
     exact polynomial identity in F_p[R, b] and hence Eq. (eq:conductor) in F_p(E_p).

Writes timing-free deterministic JSON to ../certs/conductor_1398_cert.json.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from ref_common import N_B, P, load_rows

DATA_DIR = HERE.parent / "data"
OUT_JSON = HERE.parent / "certs" / "conductor_1398_cert.json"

N_SLICES_REQUIRED = 1398
R_START = 30
XS = [0, 1, 2, 3, 4]
TS = list(range(3, 35))  # 32 points (> max deg_t(r_i) = 30; lets us assert [t^31] r_i == 0)

inv_p = lambda a: pow(int(a) % P, -1, P)


def _lagrange_basis_fp(pts: list[int]) -> list[list[int]]:
    n = len(pts)
    Ls = []
    for i, xi in enumerate(pts):
        num = nmod_poly([1], P)
        den = 1
        for j, xj in enumerate(pts):
            if j != i:
                num = num * nmod_poly([(-xj) % P, 1], P)
                den = (den * (xi - xj)) % P
        idn = inv_p(den)
        cs = [(int(num[k]) * idn) % P for k in range(n)]
        Ls.append(cs)
    return Ls


def _build_ell_bar_poly() -> nmod_poly:
    """Exact mod-p polynomial ell_bar(R) from the characteristic-zero factorization
    2^242 * 3^60 * 5^126 * R^3 (R+1)^8 (R-5)^6 (R+5)^6 (R-25)^57 (R^2+25)^9 P^9 Q^9 L_-^17 L_+^17 H_2^8 H_4^4.
    """
    zc = lambda *a: nmod_poly([int(c) % P for c in a], P)
    c_const = pow(2, 242, P) * pow(3, 60, P) * pow(5, 126, P) % P
    ell = nmod_poly([c_const], P)
    factors = [
        (zc(0, 1), 3),
        (zc(1, 1), 8),
        (zc(-5, 1), 6),
        (zc(5, 1), 6),
        (zc(-25, 1), 57),
        (zc(25, 0, 1), 9),
        (zc(25, 6, 1), 9),
        (zc(25, -6, 1), 9),
        (zc(-25, -8, 1), 17),
        (zc(-25, 8, 1), 17),
        (zc(-75, -8, 3), 8),
        (zc(15625, 0, -226, 0, 25), 4),
    ]
    for f, e in factors:
        ell = ell * (f ** e)
    assert ell.degree() == 234 and int(ell[234]) == 953287
    return ell


# Worker globals (initialized once per worker process)
_W_CONST = {}


def _init_worker() -> None:
    z = nmod_poly([0, 1], P)
    Pz = nmod_poly([25, 6, 1], P)
    Qz = nmod_poly([25, P - 6, 1], P)
    m25 = nmod_poly([25, P - 1], P)
    Om = z * Pz * Qz * m25
    Om0 = Pz * Qz * m25
    Om25 = z * Pz * Qz
    Om1 = Om.derivative()
    Om2 = Om1.derivative()
    _W_CONST["Om"] = [int(c) for c in Om.coeffs()]
    _W_CONST["Om1"] = [int(c) for c in Om1.coeffs()]
    _W_CONST["Om_sq"] = [int(c) for c in (Om * Om).coeffs()]
    _W_CONST["OmOm1"] = [int(c) for c in (Om * Om1).coeffs()]
    _W_CONST["comb_om"] = [int(c) for c in (3 * (2 * Om1 * Om1 - Om * Om2)).coeffs()]
    _W_CONST["Q_om"] = [int(c) for c in ((P - 3) * (3 * Om0 * Om0 - 4 * Om0 * Om25 + 8 * Om25 * Om25)).coeffs()]
    _W_CONST["L_om"] = [int(c) for c in (6 * (2 * Om25 - Om0)).coeffs()]
    _W_CONST["D24_om"] = [24 * int(c) % P for c in Om.coeffs()]
    _W_CONST["A"] = [int(c) for c in (Pz * Qz * m25).coeffs()]
    _W_CONST["B"] = [int(c) for c in (z * Pz.derivative() * Qz * m25).coeffs()]
    _W_CONST["C"] = [int(c) for c in (z * Pz * Qz.derivative() * m25).coeffs()]
    _W_CONST["Dz"] = [int(c) for c in (z * Pz * Qz).coeffs()]
    _W_CONST["LX"] = _lagrange_basis_fp(XS)
    _W_CONST["LT"] = _lagrange_basis_fp(TS)
    _W_CONST["fctx"] = fmpz_mod_poly_ctx(P)


def _verify_factor_field(
    R0: int,
    ell_r: int,
    q_coeffs: list[int],
    tb_coeffs: list[int],
    taub_coeffs: list[int],
) -> tuple[bool, str]:
    """Verify exact gcd(Sigma_hat_1, Sigma_hat_2) = (t - t_cand)^2 and exact
    spectral-projector pairing tau_sigma = tau_cand over the field K = F_p[b]/(q(b)).
    """
    deg = len(q_coeffs) - 1
    if deg == 1:
        b_val = (-q_coeffs[0] * inv_p(q_coeffs[1])) % P
        t_val = tb_coeffs[0] % P if tb_coeffs else 0
        tau_val = taub_coeffs[0] % P if taub_coeffs else 0
        return _verify_fp_point(R0, ell_r, b_val, t_val, tau_val)

    fctx = _W_CONST["fctx"]
    K = fq_default_ctx(P, deg, "b", fctx(q_coeffs))
    Kt = fq_default_poly_ctx(K)
    zero, one = K(0), K(1)
    b_K = K([0, 1])
    tb_K = K(tb_coeffs)
    taub_K = K(taub_coeffs)

    Om_p = Kt([K(c) for c in _W_CONST["Om"]])
    Om1_p = Kt([K(c) for c in _W_CONST["Om1"]])
    Om_sq_p = Kt([K(c) for c in _W_CONST["Om_sq"]])
    OmOm1_p = Kt([K(c) for c in _W_CONST["OmOm1"]])
    comb_om_p = Kt([K(c) for c in _W_CONST["comb_om"]])
    Q_om_p = Kt([K(c) for c in _W_CONST["Q_om"]])
    L_om_p = Kt([K(c) for c in _W_CONST["L_om"]])
    D24_om_p = Kt([K(c) for c in _W_CONST["D24_om"]])
    A_p = Kt([K(c) for c in _W_CONST["A"]])
    B_p = Kt([K(c) for c in _W_CONST["B"]])
    C_p = Kt([K(c) for c in _W_CONST["C"]])
    Dz_p = Kt([K(c) for c in _W_CONST["Dz"]])
    z_mR = Kt([K(P - R0), one])
    zm = Kt([zero, one])

    PR = (R0 * R0 + 6 * R0 + 25) % P
    QR = (R0 * R0 - 6 * R0 + 25) % P
    kR = (R0 - 25) * PR * QR % P
    kR_K = K(kR)
    c1 = K(R0 * PR * QR % P)
    c2 = K((-R0 * (2 * R0 + 6) * (R0 - 25) * QR) % P)
    c3 = K((-R0 * (2 * R0 - 6) * (R0 - 25) * PR) % P)

    # Pre-split F(z) = F0(z) + t * F1(z), Fs = Fs0 + t * Fs1, dF = dF0 + t * dF1,
    # JF = JF0 + t * JF1, KF = KF0 + t * KF1 (eliminates 31 redundant linear derivative passes!)
    F0 = A_p * (c1 + b_K * c2) + B_p * (b_K * kR_K) + Dz_p * kR_K
    F1 = A_p * (c3 - c2) + (C_p - B_p) * kR_K
    Fs0, rem0 = divmod(F0, z_mR)
    Fs1, rem1 = divmod(F1, z_mR)
    assert rem0.is_zero() and rem1.is_zero()
    dF0, dF1 = F0.derivative(), F1.derivative()
    F0_2, F1_2 = dF0.derivative(), dF1.derivative()
    F0_3, F1_3 = F0_2.derivative(), F1_2.derivative()
    JF0 = F0_2 * Om_p - dF0 * Om1_p * K(2)
    JF1 = F1_2 * Om_p - dF1 * Om1_p * K(2)
    KF0 = F0_3 * Om_sq_p - F0_2 * OmOm1_p * K(3) + dF0 * comb_om_p
    KF1 = F1_3 * Om_sq_p - F1_2 * OmOm1_p * K(3) + dF1 * comb_om_p
    dFs0, dFs1 = Fs0.derivative(), Fs1.derivative()

    def mul_mat4(gr, f4m):
        cols = []
        cur = gr
        for _ in range(4):
            cols.append([cur[i] for i in range(4)])
            cur = (cur * zm) % f4m
        return [[cols[j][i] for j in range(4)] for i in range(4)]

    def det4(m):
        def d2(a, b, c, d):
            return a * d - b * c

        def d3(r0, r1, r2, cc0, cc1, cc2):
            return (
                m[r0][cc0] * d2(m[r1][cc1], m[r1][cc2], m[r2][cc1], m[r2][cc2])
                - m[r0][cc1] * d2(m[r1][cc0], m[r1][cc2], m[r2][cc0], m[r2][cc2])
                + m[r0][cc2] * d2(m[r1][cc0], m[r1][cc1], m[r2][cc0], m[r2][cc1])
            )

        return (
            m[0][0] * d3(1, 2, 3, 1, 2, 3)
            - m[0][1] * d3(1, 2, 3, 0, 2, 3)
            + m[0][2] * d3(1, 2, 3, 0, 1, 3)
            - m[0][3] * d3(1, 2, 3, 0, 1, 2)
        )

    LX = _W_CONST["LX"]
    LT = _W_CONST["LT"]
    rr_vals = [[] for _ in range(5)]
    z_vals = []
    d_vals = []

    for tv in TS:
        tK = K(tv)
        Fs = Fs0 + Fs1 * tK
        if Fs.degree() != 4:
            return False, f"Fs degree drop at t={tv}"
        lc = Fs[4]
        dF = dF0 + dF1 * tK
        JF = JF0 + JF1 * tK
        KF = KF0 + KF1 * tK
        dF2 = dF * dF
        Dn = D24_om_p * dF2 * dF
        if Dn.degree() != 18:
            return False, f"Dn degree drop at t={tv}"
        Nn = Q_om_p * dF2 + L_om_p * JF * dF + KF * dF * K(3) - JF * JF * K(5)
        f4m = Fs * (one / lc)
        MD = mul_mat4(Dn % f4m, f4m)
        MN = mul_mat4(Nn % f4m, f4m)
        lc18 = lc ** 18
        r_at_X = []
        for xv in XS:
            xk = K(xv)
            M = [[MD[i][j] * xk - MN[i][j] for j in range(4)] for i in range(4)]
            r_at_X.append(lc18 * det4(M))
        for deg_y in range(5):
            val = zero
            for i in range(5):
                if LX[i][deg_y]:
                    val = val + r_at_X[i] * K(LX[i][deg_y])
            rr_vals[deg_y].append(val)
        z_vals.append(lc)
        dFs = dFs0 + dFs1 * tK
        d_vals.append((lc ** 2) * det4(mul_mat4(dFs % f4m, f4m)))

    def interp_K(vals):
        n = len(vals)
        cs = [zero] * n
        for i, vi in enumerate(vals):
            Li = LT[i]
            for k in range(n):
                if Li[k]:
                    cs[k] = cs[k] + vi * K(Li[k])
        return Kt(cs)

    r_p = [interp_K(rr_vals[i]) for i in range(5)]
    for i in range(5):
        if r_p[i].degree() > 30:
            return False, f"r_p[{i}] deg > 30"
    zeta_p = interp_K(z_vals)
    disc_p = interp_K(d_vals)
    if zeta_p.degree() > 1 or disc_p.degree() > 6:
        return False, "zeta/disc degree exceeded"
    e_p = []
    zz_p = zeta_p * zeta_p
    for i in range(5):
        q_i, rem_i = divmod(r_p[i], zz_p)
        if not rem_i.is_zero():
            return False, f"zeta^2 does not divide r_p[{i}]"
        e_p.append(q_i)
    Z_p = e_p[4] * e_p[2] * K(4) - e_p[3] * e_p[3]
    num1 = e_p[4] * e_p[4] * e_p[1] * K(8) - e_p[3] * Z_p
    num2 = e_p[4] * e_p[4] * e_p[4] * e_p[0] * K(64) - Z_p * Z_p
    tt = Kt([zero, one])
    Lp = disc_p * tt * (Kt([b_K]) - tt)
    Lp5 = Lp ** 5
    S1, rem1 = divmod(num1, Lp5)
    S2, rem2 = divmod(num2, Lp5)
    if not (rem1.is_zero() and rem2.is_zero()):
        return False, "Lambda^5 does not divide num1/num2"
    if S1.degree() != 41 or S1[41] != K(ell_r):
        return False, "S1 degree or leading coeff != ell_bar(r)"

    g12 = S1.gcd(S2)
    g12 = g12 * (one / g12[g12.degree()])
    target = (tt - Kt([tb_K])) ** 2
    if g12 != target:
        return False, f"gcd(S1, S2) != (t - t_cand)^2 (deg={g12.degree()})"

    # Now verify exact 2+2 pairing, non-degeneracy, Ferrari cubic, and spectral-projector tau_sigma at t = tb_K
    Fs = Fs0 + Fs1 * tb_K
    if Fs.degree() != 4:
        return False, "Fs deg != 4 at t_cand"
    lc = Fs[4]
    f4m = Fs * (one / lc)
    dFs = dFs0 + dFs1 * tb_K
    disc_at = (lc ** 2) * det4(mul_mat4(dFs % f4m, f4m))
    if disc_at.is_zero():
        return False, "Disc_z(Fs) == 0 at t_cand"
    dF = dF0 + dF1 * tb_K
    JF = JF0 + JF1 * tb_K
    KF = KF0 + KF1 * tb_K
    dF2 = dF * dF
    Dn = D24_om_p * dF2 * dF
    Nn = Q_om_p * dF2 + L_om_p * JF * dF + KF * dF * K(3) - JF * JF * K(5)
    MD = mul_mat4(Dn % f4m, f4m)
    MN = mul_mat4(Nn % f4m, f4m)

    # Invert 4x4 MD over the field K via Gauss-Jordan
    aug = [list(MD[i]) + [one if i == j else zero for j in range(4)] for i in range(4)]
    for col in range(4):
        piv = next((r for r in range(col, 4) if not aug[r][col].is_zero()), None)
        if piv is None:
            return False, "M_D singular at t_cand"
        aug[col], aug[piv] = aug[piv], aug[col]
        ip = one / aug[col][col]
        aug[col] = [x * ip for x in aug[col]]
        for r in range(4):
            if r != col and not aug[r][col].is_zero():
                fc = aug[r][col]
                aug[r] = [aug[r][k] - fc * aug[col][k] for k in range(8)]
    invMD = [row[4:] for row in aug]

    def mm4(A, B):
        return [[sum((A[i][k] * B[k][j] for k in range(4)), zero) for j in range(4)] for i in range(4)]

    Mh = [[x * kR_K for x in row] for row in mm4(invMD, MN)]
    Mh2 = mm4(Mh, Mh)
    tr1 = Mh[0][0] + Mh[1][1] + Mh[2][2] + Mh[3][3]
    tr2 = Mh2[0][0] + Mh2[1][1] + Mh2[2][2] + Mh2[3][3]
    inv2 = K(inv_p(2))
    inv8 = K(inv_p(8))
    inv4 = K(inv_p(4))
    s1 = tr1 * inv2
    s2 = (tr1 * tr1 - tr2 * K(2)) * inv8
    disc_H = s1 * s1 - s2 * K(4)
    if disc_H.is_zero():
        return False, "H_1 == H_2 at t_cand"
    for i in range(4):
        for j in range(4):
            if not (Mh2[i][j] - s1 * Mh[i][j] + (s2 if i == j else zero)).is_zero():
                return False, "Mh^2 - s1 Mh + s2 I != 0"

    # Ferrari cubic & simple root check
    f0, f1, f2, f3, zt = Fs[0], Fs[1], Fs[2], Fs[3], Fs[4]
    fer = (
        taub_K * taub_K * taub_K
        - f2 * taub_K * taub_K
        + (f1 * f3 - zt * f0 * K(4)) * taub_K
        - (f0 * f3 * f3 - zt * f0 * f2 * K(4) + zt * f1 * f1)
    )
    fer_p = K(3) * taub_K * taub_K - K(2) * f2 * taub_K + (f1 * f3 - zt * f0 * K(4))
    if not fer.is_zero() or fer_p.is_zero():
        return False, "Ferrari cubic or simplicity failed"

    # Spectral-projector trace check for exact equal-h pairing tau_sigma
    Mz = mul_mat4(zm % f4m, f4m)
    Mz2 = mm4(Mz, Mz)
    Dmat = [[Mh[i][j] * K(2) - (s1 if i == j else zero) for j in range(4)] for i in range(4)]
    DZ = mm4(Dmat, Mz)
    DZ2 = mm4(DZ, DZ)
    trZ = Mz[0][0] + Mz[1][1] + Mz[2][2] + Mz[3][3]
    trZ2 = Mz2[0][0] + Mz2[1][1] + Mz2[2][2] + Mz2[3][3]
    trDZ = DZ[0][0] + DZ[1][1] + DZ[2][2] + DZ[3][3]
    trDZ2 = DZ2[0][0] + DZ2[1][1] + DZ2[2][2] + DZ2[3][3]
    tau_exact = zt * (trZ * trZ - trZ2 + (trDZ * trDZ - trDZ2) / disc_H) * inv4
    if tau_exact != taub_K:
        return False, "Spectral-projector tau_sigma mismatch"
    return True, "ok"


def _verify_fp_point(R0: int, ell_r: int, b_val: int, t_val: int, tau_val: int) -> tuple[bool, str]:
    """Fast pure-F_p specialization for degree-1 factors q(b) = b - b_val."""
    Om_p = nmod_poly(_W_CONST["Om"], P)
    Om1_p = nmod_poly(_W_CONST["Om1"], P)
    Om_sq_p = nmod_poly(_W_CONST["Om_sq"], P)
    OmOm1_p = nmod_poly(_W_CONST["OmOm1"], P)
    comb_om_p = nmod_poly(_W_CONST["comb_om"], P)
    Q_om_p = nmod_poly(_W_CONST["Q_om"], P)
    L_om_p = nmod_poly(_W_CONST["L_om"], P)
    D24_om_p = nmod_poly(_W_CONST["D24_om"], P)
    A_p = nmod_poly(_W_CONST["A"], P)
    B_p = nmod_poly(_W_CONST["B"], P)
    C_p = nmod_poly(_W_CONST["C"], P)
    Dz_p = nmod_poly(_W_CONST["Dz"], P)
    z_mR = nmod_poly([P - R0, 1], P)

    PR = (R0 * R0 + 6 * R0 + 25) % P
    QR = (R0 * R0 - 6 * R0 + 25) % P
    kR = (R0 - 25) * PR * QR % P
    c1 = (R0 * PR * QR) % P
    c2 = (-R0 * (2 * R0 + 6) * (R0 - 25) * QR) % P
    c3 = (-R0 * (2 * R0 - 6) * (R0 - 25) * PR) % P

    F0 = A_p * ((c1 + b_val * c2) % P) + B_p * (b_val * kR % P) + Dz_p * kR
    F1 = A_p * ((c3 - c2) % P) + (C_p - B_p) * kR
    Fs0, rem0 = divmod(F0, z_mR)
    Fs1, rem1 = divmod(F1, z_mR)
    assert rem0.is_zero() and rem1.is_zero()
    dF0, dF1 = F0.derivative(), F1.derivative()
    F0_2, F1_2 = dF0.derivative(), dF1.derivative()
    F0_3, F1_3 = F0_2.derivative(), F1_2.derivative()
    JF0 = F0_2 * Om_p - dF0 * Om1_p * 2
    JF1 = F1_2 * Om_p - dF1 * Om1_p * 2
    KF0 = F0_3 * Om_sq_p - F0_2 * OmOm1_p * 3 + dF0 * comb_om_p
    KF1 = F1_3 * Om_sq_p - F1_2 * OmOm1_p * 3 + dF1 * comb_om_p
    dFs0, dFs1 = Fs0.derivative(), Fs1.derivative()

    LX = _W_CONST["LX"]
    LT = _W_CONST["LT"]
    rr_vals = [[] for _ in range(5)]
    z_vals = []
    d_vals = []
    for tv in TS:
        Fs = Fs0 + Fs1 * tv
        if Fs.degree() != 4:
            return False, f"fp Fs deg drop at t={tv}"
        dF = dF0 + dF1 * tv
        JF = JF0 + JF1 * tv
        KF = KF0 + KF1 * tv
        dF2 = dF * dF
        Dn = D24_om_p * dF2 * dF
        if Dn.degree() != 18:
            return False, f"fp Dn deg drop at t={tv}"
        Nn = Q_om_p * dF2 + L_om_p * JF * dF + KF * dF * 3 - JF * JF * 5
        r_at_X = []
        for xv in XS:
            poly_x = Dn * xv - Nn
            if poly_x.degree() != 18:
                return False, f"fp (X*Dn - Nn) deg drop at t={tv}, X={xv}"
            r_at_X.append(int(Fs.resultant(poly_x)))
        for deg_y in range(5):
            rr_vals[deg_y].append(sum(r_at_X[i] * LX[i][deg_y] for i in range(5)) % P)
        lc = int(Fs[4])
        z_vals.append(lc)
        dFs = dFs0 + dFs1 * tv
        d_vals.append(int(Fs.resultant(dFs)) * inv_p(lc) % P)

    def interp_fp(vals):
        n = len(vals)
        cs = [0] * n
        for i, vi in enumerate(vals):
            Li = LT[i]
            for k in range(n):
                if Li[k]:
                    cs[k] = (cs[k] + vi * Li[k]) % P
        return nmod_poly(cs, P)

    r_p = [interp_fp(rr_vals[i]) for i in range(5)]
    if any(rp.degree() > 30 for rp in r_p):
        return False, "fp r_p deg > 30"
    zeta_p = interp_fp(z_vals)
    disc_p = interp_fp(d_vals)
    zz_p = zeta_p * zeta_p
    e_p = []
    for rp in r_p:
        qi, remi = divmod(rp, zz_p)
        if not remi.is_zero():
            return False, "fp zeta^2 rem != 0"
        e_p.append(qi)
    Z_p = 4 * e_p[4] * e_p[2] - e_p[3] * e_p[3]
    num1 = 8 * e_p[4] * e_p[4] * e_p[1] - e_p[3] * Z_p
    num2 = 64 * e_p[4] * e_p[4] * e_p[4] * e_p[0] - Z_p * Z_p
    tt = nmod_poly([0, 1], P)
    Lp5 = (disc_p * tt * (nmod_poly([b_val], P) - tt)) ** 5
    S1, rem1 = divmod(num1, Lp5)
    S2, rem2 = divmod(num2, Lp5)
    if not (rem1.is_zero() and rem2.is_zero()) or S1.degree() != 41 or int(S1[41]) != ell_r:
        return False, "fp S1/S2 failed"
    g12 = S1.gcd(S2)
    g12 = g12 * inv_p(int(g12[g12.degree()]))
    if g12 != (nmod_poly([(P - t_val) % P, 1], P) ** 2):
        return False, "fp gcd != (t - t_cand)^2"

    # Verify exact 2+2 pairing, Ferrari cubic, and spectral-projector tau_sigma at t_val
    Fs = Fs0 + Fs1 * t_val
    if Fs.degree() != 4:
        return False, "fp Fs deg != 4 at t_cand"
    lc = int(Fs[4])
    dFs = dFs0 + dFs1 * t_val
    if int(Fs.resultant(dFs)) == 0:
        return False, "fp Disc_z == 0"
    dF = dF0 + dF1 * t_val
    JF = JF0 + JF1 * t_val
    KF = KF0 + KF1 * t_val
    dF2 = dF * dF
    Dn = D24_om_p * dF2 * dF
    Nn = Q_om_p * dF2 + L_om_p * JF * dF + KF * dF * 3 - JF * JF * 5
    f4m = Fs * inv_p(lc)
    zm = nmod_poly([0, 1], P)

    def mm_fp(gr):
        cols = []
        cur = gr % f4m
        for _ in range(4):
            cols.append([int(cur[i]) for i in range(4)])
            cur = (cur * zm) % f4m
        return [[cols[j][i] for j in range(4)] for i in range(4)]

    gg, s_inv, _ = (Dn % f4m).xgcd(f4m)
    if gg.degree() != 0:
        return False, "fp Dn not invertible mod Fs"
    h_mod = (kR * ((Nn % f4m) * s_inv * inv_p(int(gg[0])))) % f4m
    Mh = mm_fp(h_mod)
    mm4 = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(4)) % P for j in range(4)] for i in range(4)]
    Mh2 = mm4(Mh, Mh)
    tr1 = sum(Mh[i][i] for i in range(4)) % P
    tr2 = sum(Mh2[i][i] for i in range(4)) % P
    s1 = tr1 * inv_p(2) % P
    s2 = (tr1 * tr1 - 2 * tr2) * inv_p(8) % P
    disc_H = (s1 * s1 - 4 * s2) % P
    if disc_H == 0:
        return False, "fp H1 == H2"
    for i in range(4):
        for j in range(4):
            if (Mh2[i][j] - s1 * Mh[i][j] + (s2 if i == j else 0)) % P != 0:
                return False, "fp Mh^2 - s1 Mh + s2 I != 0"
    f0, f1, f2, f3, zt = [int(Fs[k]) for k in range(5)]
    fer = (pow(tau_val, 3, P) - f2 * pow(tau_val, 2, P) + (f1 * f3 - 4 * zt * f0) * tau_val - (f0 * f3 * f3 - 4 * zt * f0 * f2 + zt * f1 * f1)) % P
    fer_p = (3 * tau_val * tau_val - 2 * f2 * tau_val + f1 * f3 - 4 * zt * f0) % P
    if fer != 0 or fer_p == 0:
        return False, "fp Ferrari failed"
    Mz = mm_fp(zm)
    Mz2 = mm4(Mz, Mz)
    Dmat = [[(2 * Mh[i][j] - (s1 if i == j else 0)) % P for j in range(4)] for i in range(4)]
    DZ = mm4(Dmat, Mz)
    DZ2 = mm4(DZ, DZ)
    trZ = sum(Mz[i][i] for i in range(4)) % P
    trZ2 = sum(Mz2[i][i] for i in range(4)) % P
    trDZ = sum(DZ[i][i] for i in range(4)) % P
    trDZ2 = sum(DZ2[i][i] for i in range(4)) % P
    tau_exact = zt * ((trZ * trZ - trZ2 + (trDZ * trDZ - trDZ2) * inv_p(disc_H)) % P) * inv_p(4) % P
    if tau_exact != tau_val:
        return False, "fp spectral-projector tau mismatch"
    return True, "ok"


def _verify_slice_task(task: tuple[int, int, int, list[int], list[int], list[int]]) -> tuple[int, bool, int, str]:
    """Worker entrypoint for one slice R0: factors E_p(R0, b) and verifies every factor field."""
    R0, ell_r, d0_r, fb_c, nt_c, ns_c = task
    fb = nmod_poly(fb_c, P)
    nt = nmod_poly(nt_c, P)
    ns = nmod_poly(ns_c, P)
    eb = fb.derivative()
    if fb.degree() != N_B or fb.gcd(eb).degree() != 0:
        return R0, False, 0, "not squarefree deg 269"
    facs = fb.factor()[1]
    if any(m != 1 for _, m in facs) or sum(q.degree() for q, _ in facs) != N_B:
        return R0, False, 0, "factorization mismatch"

    # Compute t_cand, tau_cand mod fb once, then project to each irreducible factor field K_{r,m}
    g, s_inv, _ = (eb * d0_r).xgcd(fb)
    if g.degree() != 0:
        return R0, False, 0, "D0*E_b not unit mod fb"
    inv_den = (s_inv * inv_p(int(g[0]))) % fb
    tb_full = (nt * inv_den) % fb
    taub_full = (ns * inv_den) % fb

    for q, _ in facs:
        qm = q * inv_p(int(q[q.degree()]))
        q_c = [int(c) for c in qm.coeffs()]
        tb_q = tb_full % qm
        taub_q = taub_full % qm
        ok, msg = _verify_factor_field(
            R0,
            ell_r,
            q_c,
            [int(c) for c in tb_q.coeffs()],
            [int(c) for c in taub_q.coeffs()],
        )
        if not ok:
            return R0, False, len(facs), f"deg={qm.degree()}: {msg}"
    return R0, True, len(facs), "ok"


def main() -> None:
    ap = argparse.ArgumentParser(description="1,398-slice deterministic proof of Lemma 3.1 Eq. (eq:conductor).")
    ap.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 1), help="Number of worker processes.")
    args = ap.parse_args()

    t0 = time.time()
    rows = load_rows()
    E_polys = [nmod_poly(r, P) for r in rows]
    Nt_polys = [nmod_poly([int(x) for x in r], P) for r in np.load(DATA_DIR / "Nt_red.npy")]
    Ns_polys = [nmod_poly([int(x) for x in r], P) for r in np.load(DATA_DIR / "Ns_red.npy")]
    D0p = nmod_poly([int(x) for x in np.load(DATA_DIR / "Dt_red.npy")], P)
    ell_poly = _build_ell_bar_poly()

    # Step 1: Verify exact polynomial degree bounds
    q_ell, rem_ell = divmod(ell_poly, D0p)
    assert rem_ell.is_zero() and q_ell.degree() == 222
    deg_R_Nt = max(p.degree() for p in Nt_polys)
    deg_R_Ns = max(p.degree() for p in Ns_polys)
    assert deg_R_Nt == 1168 and deg_R_Ns == 1172
    assert len(Nt_polys) == N_B and len(Ns_polys) == N_B
    deg_R_cleared_t = q_ell.degree() + deg_R_Nt
    deg_R_cleared_s = q_ell.degree() + deg_R_Ns
    assert deg_R_cleared_t == 1390 <= 1393
    assert deg_R_cleared_s == 1394 <= 1397
    assert N_SLICES_REQUIRED == 1398 > max(1393, 1397)

    # Step 2: Select deterministic candidate slices r >= 30
    # Evaluate E, Nt, Ns at consecutive slices until we have 1,398 accepted slices (with small buffer for skips)
    accepted_slices: list[int] = []
    skipped_slices: list[dict] = []
    total_factor_fields = 0

    def next_batch(r_cursor: int, batch_size: int):
        tasks = []
        skipped_pre = []
        r = r_cursor
        while len(tasks) < batch_size:
            ell_r = int(ell_poly(r))
            d0_r = int(D0p(r))
            PR = (r * r + 6 * r + 25) % P
            QR = (r * r - 6 * r + 25) % P
            kR = (r - 25) * PR * QR % P
            if ell_r == 0 or d0_r == 0 or kR == 0:
                skipped_pre.append({"r": r, "reason": "exceptional_base_point"})
                r += 1
                continue
            fb = nmod_poly([int(E_polys[j](r)) for j in range(N_B + 1)], P)
            if fb.degree() != N_B or fb.gcd(fb.derivative()).degree() != 0:
                skipped_pre.append({"r": r, "reason": "ramified_or_singular_fiber"})
                r += 1
                continue
            nt = nmod_poly([int(Nt_polys[j](r)) for j in range(N_B)], P)
            ns = nmod_poly([int(Ns_polys[j](r)) for j in range(N_B)], P)
            tasks.append((
                r,
                ell_r,
                d0_r,
                [int(c) for c in fb.coeffs()],
                [int(c) for c in nt.coeffs()],
                [int(c) for c in ns.coeffs()],
            ))
            r += 1
        return r, tasks, skipped_pre

    r_cur = R_START
    if args.workers <= 1:
        _init_worker()
        while len(accepted_slices) < N_SLICES_REQUIRED:
            need = N_SLICES_REQUIRED - len(accepted_slices)
            r_cur, tasks, pre_sk = next_batch(r_cur, need)
            skipped_slices.extend(pre_sk)
            for tsk in tasks:
                r0, ok, nfac, msg = _verify_slice_task(tsk)
                if ok:
                    accepted_slices.append(r0)
                    total_factor_fields += nfac
                    if len(accepted_slices) % 200 == 0 or len(accepted_slices) == N_SLICES_REQUIRED:
                        print(f"  verified {len(accepted_slices)}/{N_SLICES_REQUIRED} slices (r={r0}, {time.time()-t0:.1f}s)", flush=True)
                else:
                    skipped_slices.append({"r": r0, "reason": msg})
    else:
        with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as ex:
            while len(accepted_slices) < N_SLICES_REQUIRED:
                need = N_SLICES_REQUIRED - len(accepted_slices)
                r_cur, tasks, pre_sk = next_batch(r_cur, need)
                skipped_slices.extend(pre_sk)
                for r0, ok, nfac, msg in ex.map(_verify_slice_task, tasks, chunksize=8):
                    if ok:
                        accepted_slices.append(r0)
                        total_factor_fields += nfac
                    else:
                        skipped_slices.append({"r": r0, "reason": msg})
                print(
                    f"  verified {len(accepted_slices)}/{N_SLICES_REQUIRED} full fibers "
                    f"(last r={accepted_slices[-1] if accepted_slices else r_cur}, {time.time()-t0:.1f}s)",
                    flush=True,
                )

    assert len(accepted_slices) == N_SLICES_REQUIRED
    assert len(skipped_slices) == 0, f"Unexpected skipped slices: {skipped_slices[:5]}"
    assert accepted_slices == sorted(set(accepted_slices))
    slices_sha256 = hashlib.sha256(",".join(map(str, accepted_slices)).encode("ascii")).hexdigest()

    cert = {
        "p": P,
        "degree_bounds_checked": {
            "deg_R_ell_bar": ell_poly.degree(),
            "deg_R_D0": D0p.degree(),
            "D0_divides_ell_bar": True,
            "deg_R_ell_over_D0": q_ell.degree(),
            "deg_R_Nt_red": deg_R_Nt,
            "deg_R_Ns_red": deg_R_Ns,
            "deg_R_cleared_t": deg_R_cleared_t,
            "deg_R_cleared_tau_sigma": deg_R_cleared_s,
            "lagrange_bound_t": 1393,
            "lagrange_bound_tau_sigma": 1397,
            "deg_b_max": N_B - 1,
        },
        "full_fiber_verification": {
            "required_slices_exceeding_1397": N_SLICES_REQUIRED,
            "verified_full_slices": len(accepted_slices),
            "first_slice_r": accepted_slices[0],
            "last_slice_r": accepted_slices[-1],
            "skipped_slices_count": len(skipped_slices),
            "skipped_slices": sorted(skipped_slices, key=lambda d: d["r"]),
            "total_irreducible_factor_fields_verified": total_factor_fields,
            "total_geometric_sheets_verified": len(accepted_slices) * N_B,
            "t_interpolation_points": len(TS),
            "all_slices_exact_CRT_field_decomposition": True,
            "all_factor_fields_gcd_S1_S2_eq_t_minus_tb_sq": True,
            "all_factor_fields_distinct_2plus2_eigenvalues": True,
            "all_factor_fields_spectral_projector_tau_sigma_exact": True,
            "accepted_slices_sha256": slices_sha256,
        },
        "all_passed": True,
    }
    with OUT_JSON.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(cert, indent=2) + "\n")
    elapsed = round(time.time() - t0, 2)
    print(
        f"[ALL PASS] Certified Lemma 3.1 Eq. (eq:conductor) across {len(accepted_slices)} full fibers "
        f"({total_factor_fields} irreducible factor fields, {len(accepted_slices)*N_B:,} sheets) in {elapsed}s!"
    )


if __name__ == "__main__":
    main()
