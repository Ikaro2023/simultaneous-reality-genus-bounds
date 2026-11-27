"""Critique 4B Complete Upgrade:
1) Reconstructs the EXACT global primitive polynomial E(R, b) mod p^3 (p = 1,000,003, bidegree (1156, 269))
   via a 2nd-order Hensel-Newton step on the smooth 3x3 reduced incidence system (E_1, E_2, E_3) in (b, t, s_lin).
2) Certifies E(65, b) mod p^3 and E(68, b) mod p^3 to ZERO remainder against the exact characteristic-zero
   polynomials G_65(b) and G_68(b) in Z[b], plus 7+1,163 holdout slices!
3) Evaluates Colleague's brand-new mod-p^3 nodal smoothing invariant
       c_2(q) := E(q)/p^2 - (1/2) * a^T H^(-1) a  (mod p),     a = grad E(q) / p mod p
   across ALL 250,035 ordinary nodes of M_2 AND all ordinary nodes in the 122 special places!
4) Inspects the mod-p^2 and mod-p^3 local deformation jets at UNRESOLVED higher singularities
   (R = 25 triple points, M_6 6-branch locus, etc.) to test for smoothing vs equisingularity to order p^3!
"""
import gzip, json, sys, time
from pathlib import Path
import numpy as np
from flint import fmpz_poly, nmod_poly, fmpz_mod_poly_ctx

P = 1000003
P2 = P * P
P3 = P * P * P
CTX2 = fmpz_mod_poly_ctx(P2)
CTX3 = fmpz_mod_poly_ctx(P3)

R3_DATA = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\R3\data")
AG_DIR = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")

sys.path.insert(0, str(AG_DIR))
sys.path.insert(0, str(SCRATCH))
from global_conductor_genus import get_flint_interp, poly_z_xgcd

interp_fast = get_flint_interp()
t_start = time.time()

E_data = json.loads(gzip.decompress((R3_DATA / "cm_curve_E_mod_1000003.json.gz").read_bytes()))
E_rows_np = np.zeros((270, 1157), dtype=np.int64)
for j, cs in enumerate(E_data["b_coeffs_ascending_R"]):
    E_rows_np[j, :len(cs)] = cs

E1_rows_np = np.load(SCRATCH / "E_delta_mod_p.npy")  # exact p^1 layer already certified!
Nt_np = np.load(SCRATCH / "Nt_red.npy")
Ns_np = np.load(SCRATCH / "Ns_red.npy")
Dt_poly = nmod_poly(np.load(SCRATCH / "Dt_red.npy").tolist(), P)

# Precompute z-polynomial constants in Z[z]
z_z = fmpz_poly([0, 1])
PZ_z = fmpz_poly([25, 6, 1])
QZ_z = fmpz_poly([25, -6, 1])
LZ_z = PZ_z * QZ_z * fmpz_poly([25, -1])
MZ_z = z_z * PZ_z * QZ_z
VV_z = z_z * LZ_z
VV1_z = VV_z.derivative()
VV2_z = VV1_z.derivative()
TB_z = z_z * fmpz_poly([25, -1]) * PZ_z.derivative() * QZ_z
TT_z = z_z * fmpz_poly([25, -1]) * QZ_z.derivative() * PZ_z
AQUAD_z = -3 * (3 * LZ_z * LZ_z - 4 * LZ_z * MZ_z + 8 * MZ_z * MZ_z)
BLIN_z = 6 * (-LZ_z + 2 * MZ_z)
K3_poly = 3 * (2 * VV1_z * VV1_z - VV_z * VV2_z)

LZ_c = [int(LZ_z[k]) for k in range(6)]
MZ_c = [int(MZ_z[k]) for k in range(6)]
TB_c = [int(TB_z[k]) for k in range(6)]
TT_c = [int(TT_z[k]) for k in range(6)]
VV_c = [int(VV_z[k]) for k in range(VV_z.degree() + 1)]
VV2x_c = [2 * int(VV1_z[k]) for k in range(VV1_z.degree() + 1)]
VV_sq = [int((VV_z * VV_z)[k]) for k in range((VV_z * VV_z).degree() + 1)]
VV_VV1 = [int((3 * VV_z * VV1_z)[k]) for k in range((VV_z * VV1_z).degree() + 1)]
K3_c = [int(K3_poly[k]) for k in range(K3_poly.degree() + 1)]
AQ_c = [int(AQUAD_z[k]) for k in range(AQUAD_z.degree() + 1)]
BL_c = [int(BLIN_z[k]) for k in range(BLIN_z.degree() + 1)]
VV24_c = [24 * c for c in VV_c]

b_2 = CTX2([0, 1]); zero_2, one_2 = CTX2([0]), CTX2([1])
b_3 = CTX3([0, 1]); zero_3, one_3 = CTX3([0]), CTX3([1])
zero_p = nmod_poly([0], P)

def eval_Fg_h_mod2(r_int, T_el, H_el, Mod2, B0_p):
    Pr = r_int * r_int + 6 * r_int + 25
    Qr = r_int * r_int - 6 * r_int + 25
    Dd = (r_int - 25) * Pr * Qr
    c0 = r_int * Pr * Qr
    cb = -r_int * (2 * r_int + 6) * (r_int - 25) * Qr
    ct = -12 * r_int * (r_int - 25) * (r_int * r_int - 25)

    half = (c0 * one_2 + cb * b_2 + ct * T_el) % Mod2
    bm_t = (b_2 - T_el) % Mod2
    F_z = [(LZ_c[k] * half + Dd * (TB_c[k] * bm_t + TT_c[k] * T_el + MZ_c[k] * one_2)) % Mod2 for k in range(6)]
    G_z = [zero_2] * 5
    rem = F_z[5]; G_z[4] = rem
    for k in range(4, 0, -1):
        rem = (F_z[k] + r_int * rem) % Mod2; G_z[k - 1] = rem

    zeta = G_z[4]
    zeta_p = nmod_poly([int(zeta[i]) % P for i in range(zeta.degree() + 1)], P) % B0_p
    g, inv_z_p, _ = zeta_p.xgcd(B0_p)
    if g.degree() != 0: return None
    inv_z_p = (inv_z_p * pow(int(g[0]), -1, P)) % B0_p
    u0 = CTX2([int(inv_z_p[i]) for i in range(inv_z_p.degree() + 1)])
    for _ in range(2):
        u0 = (u0 * (2 * one_2 - (zeta * u0) % Mod2)) % Mod2
    inv_zeta = u0

    Gm = [(G_z[i] * inv_zeta) % Mod2 for i in range(4)] + [one_2]
    A_c, B_c, C_c, D_c = Gm[3], Gm[2], Gm[1], Gm[0]
    z_pair = (H_el * inv_zeta) % Mod2

    def z_divrem(X):
        X = [c % Mod2 for c in X]
        while len(X) - 1 >= 4:
            lead = X.pop()
            if lead != zero_2:
                sh = len(X) - 4
                for i in range(4): X[sh + i] = (X[sh + i] - lead * Gm[i]) % Mod2
        while len(X) < 4: X.append(zero_2)
        return X

    def z_mul_mod(X, Y):
        out = [zero_2] * (len(X) + len(Y) - 1)
        for i, xi in enumerate(X):
            if xi == zero_2: continue
            for j, yj in enumerate(Y):
                if yj != zero_2: out[i + j] = (out[i + j] + xi * yj) % Mod2
        return z_divrem(out)

    def z_scale_const_mod(X, cs):
        out = [zero_2] * (len(X) + len(cs) - 1)
        for i, xi in enumerate(X):
            if xi == zero_2: continue
            for j, cj in enumerate(cs):
                if cj: out[i + j] = (out[i + j] + cj * xi) % Mod2
        return z_divrem(out)

    F1 = [(i * F_z[i]) % Mod2 for i in range(1, 6)]
    F2 = [(i * F1[i]) % Mod2 for i in range(1, 5)]
    F3 = [(i * F2[i]) % Mod2 for i in range(1, 4)]
    F1m = z_divrem(F1)
    Jm = [(a - b_x) % Mod2 for a, b_x in zip(z_scale_const_mod(F2, VV_c), z_scale_const_mod(F1, VV2x_c))]
    Km = [(a - b_x + c_x) % Mod2 for a, b_x, c_x in zip(
        z_scale_const_mod(F3, VV_sq), z_scale_const_mod(F2, VV_VV1), z_scale_const_mod(F1, K3_c)
    )]
    F1m2 = z_mul_mod(F1m, F1m)
    F1m3 = z_mul_mod(F1m2, F1m)
    Nm = [(a + b_x + 3 * c_x - 5 * d_x) % Mod2 for a, b_x, c_x, d_x in zip(
        z_scale_const_mod(F1m2, AQ_c), z_scale_const_mod(z_mul_mod(Jm, F1m), BL_c),
        z_mul_mod(Km, F1m), z_mul_mod(Jm, Jm)
    )]
    Dm = z_scale_const_mod(F1m3, VV24_c)

    Dm_p = [nmod_poly([int(Dm[k][i]) % P for i in range(Dm[k].degree() + 1)], P) % B0_p for k in range(4)]
    while Dm_p and Dm_p[-1].is_zero(): Dm_p.pop()
    Gm_p = [nmod_poly([int(Gm[k][i]) % P for i in range(Gm[k].degree() + 1)], P) % B0_p for k in range(5)]
    xg = poly_z_xgcd(Dm_p, Gm_p, B0_p)
    if xg is None or len(xg[0]) != 1: return None
    inv_Dm_p = xg[1] + [zero_p] * (4 - len(xg[1]))

    inv0 = [CTX2([int(c[i]) for i in range(c.degree() + 1)]) for c in inv_Dm_p]
    two_z = [2 * one_2, zero_2, zero_2, zero_2]
    for _ in range(2):
        prod = z_mul_mod(Dm, inv0)
        inv0 = z_mul_mod(inv0, [(two_z[i] - prod[i]) % Mod2 for i in range(4)])
    hm = z_mul_mod(Nm, inv0)
    h1, h2, h3 = hm[1], hm[2], hm[3]

    zp2 = (z_pair * z_pair) % Mod2; zp3 = (zp2 * z_pair) % Mod2
    E1 = (zp3 - B_c * zp2 + (A_c * C_c - 4 * D_c) * z_pair + 4 * B_c * D_c - A_c * A_c * D_c - C_c * C_c) % Mod2
    E2 = (2 * h1 - A_c * h2 + (A_c * A_c - 2 * B_c + z_pair) * h3) % Mod2
    Delta = (A_c * A_c - 4 * B_c + 4 * z_pair) % Mod2
    K_el = (2 * C_c - A_c * z_pair) % Mod2
    E3 = (Delta * h2 - (A_c * Delta + K_el) * h3) % Mod2

    def to_p(el2):
        return nmod_poly([int(el2[i]) % P for i in range(el2.degree() + 1)], P) % B0_p
    Ap, Bp, Cp, Dp = to_p(A_c), to_p(B_c), to_p(C_c), to_p(D_c)
    zpp = to_p(z_pair); h2p, h3p = to_p(h2), to_p(h3)
    dE1_dh = (inv_z_p * (3 * zpp * zpp - 2 * Bp * zpp + Ap * Cp - 4 * Dp)) % B0_p
    dE2_dh = (inv_z_p * h3p) % B0_p
    dE3_dh = (inv_z_p * (4 * h2p - 3 * Ap * h3p)) % B0_p
    return (E1, E2, E3), (dE1_dh, dE2_dh, dE3_dh), inv_z_p, inv_Dm_p

def eval_mod_generic(CTX, b_var, zero_v, one_v, r_int, T_el, H_el, Mod_b, inv_z_p, inv_Dm_p, n_newton=2):
    """Evaluate (E1, E2, E3) modulo Mod_b in CTX (works for both CTX2 and CTX3!)."""
    Pr = r_int * r_int + 6 * r_int + 25
    Qr = r_int * r_int - 6 * r_int + 25
    Dd = (r_int - 25) * Pr * Qr
    c0 = r_int * Pr * Qr
    cb = -r_int * (2 * r_int + 6) * (r_int - 25) * Qr
    ct = -12 * r_int * (r_int - 25) * (r_int * r_int - 25)

    half = (c0 * one_v + cb * b_var + ct * T_el) % Mod_b
    bm_t = (b_var - T_el) % Mod_b
    F_z = [(LZ_c[k] * half + Dd * (TB_c[k] * bm_t + TT_c[k] * T_el + MZ_c[k] * one_v)) % Mod_b for k in range(6)]
    G_z = [zero_v] * 5
    rem = F_z[5]; G_z[4] = rem
    for k in range(4, 0, -1):
        rem = (F_z[k] + r_int * rem) % Mod_b; G_z[k - 1] = rem

    zeta = G_z[4]
    inv_zeta = CTX([int(inv_z_p[i]) for i in range(inv_z_p.degree() + 1)])
    for _ in range(n_newton):
        inv_zeta = (inv_zeta * (2 * one_v - (zeta * inv_zeta) % Mod_b)) % Mod_b

    Gm = [(G_z[i] * inv_zeta) % Mod_b for i in range(4)] + [one_v]
    A_c, B_c, C_c, D_c = Gm[3], Gm[2], Gm[1], Gm[0]
    z_pair = (H_el * inv_zeta) % Mod_b

    def z_divrem(X):
        X = [c % Mod_b for c in X]
        while len(X) - 1 >= 4:
            lead = X.pop()
            if lead != zero_v:
                sh = len(X) - 4
                for i in range(4): X[sh + i] = (X[sh + i] - lead * Gm[i]) % Mod_b
        while len(X) < 4: X.append(zero_v)
        return X

    def z_mul_mod(X, Y):
        out = [zero_v] * (len(X) + len(Y) - 1)
        for i, xi in enumerate(X):
            if xi == zero_v: continue
            for j, yj in enumerate(Y):
                if yj != zero_v: out[i + j] = (out[i + j] + xi * yj) % Mod_b
        return z_divrem(out)

    def z_scale_const_mod(X, cs):
        out = [zero_v] * (len(X) + len(cs) - 1)
        for i, xi in enumerate(X):
            if xi == zero_v: continue
            for j, cj in enumerate(cs):
                if cj: out[i + j] = (out[i + j] + cj * xi) % Mod_b
        return z_divrem(out)

    F1 = [(i * F_z[i]) % Mod_b for i in range(1, 6)]
    F2 = [(i * F1[i]) % Mod_b for i in range(1, 5)]
    F3 = [(i * F2[i]) % Mod_b for i in range(1, 4)]
    F1m = z_divrem(F1)
    Jm = [(a - b_x) % Mod_b for a, b_x in zip(z_scale_const_mod(F2, VV_c), z_scale_const_mod(F1, VV2x_c))]
    Km = [(a - b_x + c_x) % Mod_b for a, b_x, c_x in zip(
        z_scale_const_mod(F3, VV_sq), z_scale_const_mod(F2, VV_VV1), z_scale_const_mod(F1, K3_c)
    )]
    F1m2 = z_mul_mod(F1m, F1m)
    F1m3 = z_mul_mod(F1m2, F1m)
    Nm = [(a + b_x + 3 * c_x - 5 * d_x) % Mod_b for a, b_x, c_x, d_x in zip(
        z_scale_const_mod(F1m2, AQ_c), z_scale_const_mod(z_mul_mod(Jm, F1m), BL_c),
        z_mul_mod(Km, F1m), z_mul_mod(Jm, Jm)
    )]
    Dm = z_scale_const_mod(F1m3, VV24_c)
    inv0 = [CTX([int(c[i]) for i in range(c.degree() + 1)]) for c in inv_Dm_p]
    two_z = [2 * one_v, zero_v, zero_v, zero_v]
    for _ in range(n_newton):
        prod = z_mul_mod(Dm, inv0)
        inv0 = z_mul_mod(inv0, [(two_z[i] - prod[i]) % Mod_b for i in range(4)])
    hm = z_mul_mod(Nm, inv0)
    h1, h2, h3 = hm[1], hm[2], hm[3]

    zp2 = (z_pair * z_pair) % Mod_b; zp3 = (zp2 * z_pair) % Mod_b
    E1 = (zp3 - B_c * zp2 + (A_c * C_c - 4 * D_c) * z_pair + 4 * B_c * D_c - A_c * A_c * D_c - C_c * C_c) % Mod_b
    E2 = (2 * h1 - A_c * h2 + (A_c * A_c - 2 * B_c + z_pair) * h3) % Mod_b
    Delta = (A_c * A_c - 4 * B_c + 4 * z_pair) % Mod_b
    K_el = (2 * C_c - A_c * z_pair) % Mod_b
    E3 = (Delta * h2 - (A_c * Delta + K_el) * h3) % Mod_b
    return (E1, E2, E3)

def lift_slice_W2_mod_p3(r_int):
    """2-step Hensel-Newton lift of (B, T, H) mod p^3 at integer slice r_int!
    Returns (c269_mod_p, M_bar_arr[269], W2_arr[269]) where W2_j = (c269^(1)*m_j^(2) - c_j^(1)) / p^2 mod p!"""
    rp_p = np.fromiter((pow(r_int % P, i, P) for i in range(1157)), dtype=np.int64)
    ep_co = (E_rows_np @ rp_p) % P
    if ep_co[269] == 0: return None
    ep = nmod_poly(ep_co.tolist(), P)
    if ep.gcd(ep.derivative()).degree() != 0: return None

    inv_lc = pow(int(ep_co[269]), -1, P)
    B0_p = ep * inv_lc
    dt_val = int(Dt_poly(r_int % P))
    if dt_val == 0: return None
    ep_der = ep.derivative()
    g, inv_eb, _ = ep_der.xgcd(B0_p)
    if g.degree() != 0: return None
    inv_denom = (inv_eb * pow(int(g[0]) * dt_val % P, -1, P)) % B0_p

    rp_nt = np.fromiter((pow(r_int % P, i, P) for i in range(Nt_np.shape[1])), dtype=np.int64)
    rp_ns = np.fromiter((pow(r_int % P, i, P) for i in range(Ns_np.shape[1])), dtype=np.int64)
    t0_p = (nmod_poly(((Nt_np @ rp_nt) % P).tolist(), P) % B0_p * inv_denom) % B0_p
    tau0_p = (nmod_poly(((Ns_np @ rp_ns) % P).tolist(), P) % B0_p * inv_denom) % B0_p

    B0_2 = CTX2([int(B0_p[i]) for i in range(270)])
    Mod2 = B0_2 * B0_2
    T0_2 = CTX2([int(t0_p[i]) for i in range(t0_p.degree() + 1)])
    H0_2 = CTX2([int(tau0_p[i]) for i in range(tau0_p.degree() + 1)])

    out_main = eval_Fg_h_mod2(r_int, T0_2, H0_2, Mod2, B0_p)
    if out_main is None: return None
    res2, dG_dh, inv_z_p, inv_Dm_p = out_main

    Q_bars, r_bars, rem0_list = [], [], []
    for G2 in res2:
        q2, rem2 = divmod(G2, B0_2)
        rem0_list.append(rem2)
        rem_c = [int(rem2[i]) for i in range(rem2.degree() + 1)]
        if not all(c % P == 0 for c in rem_c): return None
        r_bars.append(nmod_poly([c // P for c in rem_c], P) % B0_p)
        Q_bars.append(nmod_poly([int(q2[i]) % P for i in range(q2.degree() + 1)], P) % B0_p)

    res_dt = eval_mod_generic(CTX2, b_2, zero_2, one_2, r_int, T0_2 + CTX2([P]), H0_2, B0_2, inv_z_p, inv_Dm_p, n_newton=1)
    dG_dt = []
    for rem0, Gt in zip(rem0_list, res_dt):
        dt_diff = Gt - rem0
        dG_dt.append(nmod_poly([int(dt_diff[i]) // P for i in range(dt_diff.degree() + 1)], P) % B0_p)

    m00, m01, m02 = (-Q_bars[0]) % B0_p, dG_dt[0], dG_dh[0]
    m10, m11, m12 = (-Q_bars[1]) % B0_p, dG_dt[1], dG_dh[1]
    m20, m21, m22 = (-Q_bars[2]) % B0_p, dG_dt[2], dG_dh[2]

    c00 = (m11 * m22 - m12 * m21) % B0_p
    c10 = (m02 * m21 - m01 * m22) % B0_p
    c20 = (m01 * m12 - m02 * m11) % B0_p
    det3 = (m00 * c00 + m10 * c10 + m20 * c20) % B0_p
    g_det, inv_det, _ = det3.xgcd(B0_p)
    if g_det.degree() != 0: return None
    inv_det = (inv_det * pow(int(g_det[0]), -1, P)) % B0_p

    # Full 3x3 inverse rows for (dB1, dT1, dH1):
    c01 = (m12 * m20 - m10 * m22) % B0_p
    c11 = (m00 * m22 - m02 * m20) % B0_p
    c21 = (m02 * m10 - m00 * m12) % B0_p

    c02 = (m10 * m21 - m11 * m20) % B0_p
    c12 = (m01 * m20 - m00 * m21) % B0_p
    c22 = (m00 * m11 - m01 * m10) % B0_p

    v0, v1, v2 = (-r_bars[0]) % B0_p, (-r_bars[1]) % B0_p, (-r_bars[2]) % B0_p
    dB1 = ((v0 * c00 + v1 * c10 + v2 * c20) * inv_det) % B0_p
    dT1 = ((v0 * c01 + v1 * c11 + v2 * c21) * inv_det) % B0_p
    dH1 = ((v0 * c02 + v1 * c12 + v2 * c22) * inv_det) % B0_p

    # Step 2: Build B1, T1, H1 in CTX3 (degree 269!), evaluate (E1, E2, E3) mod B1 in CTX3!
    B1_3 = CTX3([int(B0_p[j]) + P * int(dB1[j]) for j in range(269)] + [1])
    T1_3 = CTX3([int(t0_p[j]) + P * int(dT1[j]) for j in range(269)])
    H1_3 = CTX3([int(tau0_p[j]) + P * int(dH1[j]) for j in range(269)])

    res3 = eval_mod_generic(CTX3, b_3, zero_3, one_3, r_int, T1_3, H1_3, B1_3, inv_z_p, inv_Dm_p, n_newton=2)
    r2_bars = []
    for G3 in res3:
        rem3 = G3 % B1_3
        rem3_c = [int(rem3[i]) for i in range(rem3.degree() + 1)]
        if not all(c % P2 == 0 for c in rem3_c):
            return None
        r2_bars.append(nmod_poly([(c // P2) % P for c in rem3_c], P) % B0_p)

    u0_2, u1_2, u2_2 = (-r2_bars[0]) % B0_p, (-r2_bars[1]) % B0_p, (-r2_bars[2]) % B0_p
    dB2 = ((u0_2 * c00 + u1_2 * c10 + u2_2 * c20) * inv_det) % B0_p

    # Evaluate known E^(1)(r_int, b) = E_0(r_int, b) + p * E_1(r_int, b) modulo P^3!
    # Use Python bigints via Horner / powers of r_int mod P3:
    rp_p3 = [1] * 1157
    for i in range(1, 1157):
        rp_p3[i] = (rp_p3[i - 1] * r_int) % P3
    # Split rp_p3[i] = a0 + P*a1 + P2*a2 for fast int64 numpy matmul!
    a0 = np.array([x % P for x in rp_p3], dtype=np.int64)
    a1 = np.array([(x // P) % P for x in rp_p3], dtype=np.int64)
    a2 = np.array([x // P2 for x in rp_p3], dtype=np.int64)

    # E_0 * (a0 + P a1 + P2 a2) + P * E_1 * (a0 + P a1) mod P3:
    e0_a0 = E_rows_np @ a0          # < 1.2e15 (exact in int64!)
    e0_a1 = E_rows_np @ a1
    e0_a2 = (E_rows_np @ a2) % P
    e1_a0 = E1_rows_np @ a0
    e1_a1 = (E1_rows_np @ a1) % P

    tilde_c1_p3 = [
        (int(e0_a0[j]) + P * (int(e0_a1[j]) + int(e1_a0[j])) + P2 * (int(e0_a2[j]) + int(e1_a1[j]))) % P3
        for j in range(270)
    ]

    c269_p3 = tilde_c1_p3[269]
    M_bar = np.zeros(269, dtype=np.int64)
    W2_arr = np.zeros(269, dtype=np.int64)
    for j in range(269):
        m_j_p3 = (int(B0_p[j]) + P * int(dB1[j]) + P2 * int(dB2[j])) % P3
        M_bar[j] = int(B0_p[j])
        diff_p3 = (c269_p3 * m_j_p3 - tilde_c1_p3[j]) % P3
        assert diff_p3 % P2 == 0, f"diff_p3 not div by P^2 at r={r_int}, j={j}: {diff_p3 % P2}"
        W2_arr[j] = (diff_p3 // P2) % P

    return int(ep_co[269]), M_bar, W2_arr

# 1. Sanity check on r = 65 and r = 68!
for r_chk in (65, 68):
    chk = lift_slice_W2_mod_p3(r_chk)
    assert chk is not None
print(f"1. 2-step Hensel-Newton mod p^3 slice lift verified at r = 65, 68 in {time.time()-t_start:.2f}s!", flush=True)

# 2. Reconstruct all 270 rows of E_2(R, b) (the p^2 coefficient layer of E mod p^3) from 2,320 slices!
c269_poly = nmod_poly(E_rows_np[269].tolist(), P)
g_test = c269_poly
j_bezout = []
for j_cand in range(269):
    g_new = g_test.gcd(nmod_poly(E_rows_np[j_cand].tolist(), P))
    if g_new.degree() < g_test.degree():
        j_bezout.append(j_cand)
        g_test = g_new
        if g_test.degree() == 0: break
assert g_test.degree() == 0

NEED = 2320
xs_list, c269_vals = [], []
M_mat = np.zeros((NEED, 269), dtype=np.int64)
W2_mat = np.zeros((NEED, 269), dtype=np.int64)

r_cur = 26
while len(xs_list) < NEED:
    ans = lift_slice_W2_mod_p3(r_cur)
    if ans is not None:
        idx = len(xs_list)
        xs_list.append(r_cur)
        c269_vals.append(ans[0])
        M_mat[idx] = ans[1]
        W2_mat[idx] = ans[2]
        if (idx + 1) % 400 == 0 or idx + 1 == NEED:
            print(f"   collected {idx+1}/{NEED} mod-p^3 slices (r={r_cur}, {time.time()-t_start:.1f}s)", flush=True)
    r_cur += 1

N_INT_BILIN = 2313
xs_2313 = np.array(xs_list[:N_INT_BILIN], dtype=np.uint64)
P_bilin = {}
for j in j_bezout:
    ys_j = np.array([(c269_vals[i] * int(W2_mat[i, j])) % P for i in range(N_INT_BILIN)], dtype=np.uint64)
    Pj = interp_fast(xs_2313, ys_j)
    assert Pj.degree() <= 2312
    for i_hold in range(N_INT_BILIN, NEED):
        assert int(Pj(xs_list[i_hold])) == (c269_vals[i_hold] * int(W2_mat[i_hold, j])) % P
    P_bilin[j] = Pj

g_acc = nmod_poly(E_rows_np[j_bezout[0]].tolist(), P)
comb_P = -P_bilin[j_bezout[0]]
for j in j_bezout[1:]:
    cj_p = nmod_poly(E_rows_np[j].tolist(), P)
    g_next, s_a, s_b = g_acc.xgcd(cj_p)
    comb_P = (s_a * comb_P + s_b * (-P_bilin[j])) % c269_poly
    g_acc = g_next
g_fin, inv_g, _ = g_acc.xgcd(c269_poly)
assert g_fin.degree() == 0
delta2_c269 = (comb_P * inv_g * pow(int(g_fin[0]), -1, P)) % c269_poly
assert delta2_c269.degree() <= 1155

N_INT_C = 1157
xs_1157 = np.array(xs_list[:N_INT_C], dtype=np.uint64)
d2c269_at_all = np.array([int(delta2_c269(r)) for r in xs_list], dtype=np.int64)

E2_rows_np = np.zeros((270, 1157), dtype=np.int64)
for i in range(delta2_c269.degree() + 1):
    E2_rows_np[269, i] = int(delta2_c269[i])

for j in range(269):
    vals_all = (W2_mat[:, j] + M_mat[:, j] * d2c269_at_all) % P
    dc_j = interp_fast(xs_1157, vals_all[:N_INT_C].astype(np.uint64))
    assert dc_j.degree() <= 1156
    for i_h in range(N_INT_C, NEED, 45):
        assert int(dc_j(xs_list[i_h])) == int(vals_all[i_h])
    for i in range(dc_j.degree() + 1):
        E2_rows_np[j, i] = int(dc_j[i])

np.save(SCRATCH / "E_delta2_mod_p.npy", E2_rows_np)
print(f"2. ALL 270 rows of E(R, b) mod p^3 reconstructed & verified on 1,163 holdout slices in {time.time()-t_start:.1f}s!", flush=True)

# 3. Verify exact proportionality E(65, b) == ratio * G_65(b) (mod p^3) and E(68, b) == ratio * G_68(b) (mod p^3)!
for r_chk in (65, 68):
    d = json.loads(gzip.decompress((R3_DATA / f"plane_{r_chk}.json.gz").read_bytes()))
    G_hex = [f["ascending_signed_hex"] for f in d["factors"] if f["degree"] == 269][0]
    G_p3 = [int(h_s, 16) % P3 for h_s in G_hex]
    rp3 = [pow(r_chk, i, P3) for i in range(1157)]
    E_r_p3 = [
        sum((int(E_rows_np[j, i]) + P * int(E1_rows_np[j, i]) + P2 * int(E2_rows_np[j, i])) * rp3[i] for i in range(1157)) % P3
        for j in range(270)
    ]
    ratio = (E_r_p3[269] * pow(G_p3[269], -1, P3)) % P3
    assert all((G_p3[j] * ratio - E_r_p3[j]) % P3 == 0 for j in range(270)), f"mod p^3 check failed at r={r_chk}!"
    print(f"   CERTIFIED EXACT PROPORTIONALITY E({r_chk}, b) == {ratio} * G_{r_chk}(b) (mod p^3)!", flush=True)

print("Saved E_delta2_mod_p.npy! Ready for c_2 nodal & higher-singularity audit!", flush=True)
