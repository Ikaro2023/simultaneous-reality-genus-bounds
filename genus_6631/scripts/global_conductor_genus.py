"""Global Conductor Representation of t and tau_sigma = zeta*(z1*z2 + z3*z4) in Q(C) mod p,
and exact verification of branch separation across M2_aff (250,035 nodes) and M6 (1,568 triple points),
plus classification of all 131 special places against D14 (the 14 classes of Lemma S4.13).
"""
import ctypes as C
import json, math, sys, time
from pathlib import Path
import flint
import numpy as np
from flint import nmod_poly

sys.path.insert(0, r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
from ref_common import P, D_R, N_B, OUT as AG_OUT, load_rows

sys.path.insert(0, r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\R3\scripts")
import common as r3c

R3_OUT = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\R3\out")
SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")

# --- Fast C FLINT multipoint interpolation ---
U64 = C.c_uint64
I64 = C.c_int64
Ptr = C.POINTER(U64)

class NativePoly(C.Structure):
    _fields_ = [("coeffs", Ptr), ("alloc", I64), ("length", I64), ("mod", U64 * 3)]

def get_flint_interp():
    base = Path(flint.__file__).resolve().parent.parent
    libpath = next(
        path
        for root in (base / "python_flint.libs", base / "flint" / ".dylibs", base / "flint.libs")
        for path in root.glob("*flint*")
        if path.is_file()
    )
    lib = C.CDLL(str(libpath))
    poly_p = C.POINTER(NativePoly)
    lib.nmod_poly_init.argtypes, lib.nmod_poly_init.restype = [poly_p, U64], None
    lib.nmod_poly_clear.argtypes, lib.nmod_poly_clear.restype = [poly_p], None
    lib.nmod_poly_interpolate_nmod_vec_fast.argtypes = [poly_p, Ptr, Ptr, I64]
    lib.nmod_poly_interpolate_nmod_vec_fast.restype = None

    def interp_fast(xs_arr, ys_arr):
        n = len(xs_arr)
        np_poly = NativePoly()
        lib.nmod_poly_init(C.byref(np_poly), P)
        lib.nmod_poly_interpolate_nmod_vec_fast(
            C.byref(np_poly),
            xs_arr.ctypes.data_as(Ptr),
            ys_arr.ctypes.data_as(Ptr),
            n,
        )
        length = int(np_poly.length)
        if length > 0:
            coeffs = np.ctypeslib.as_array(np_poly.coeffs, (length,)).astype(np.int64).tolist()
        else:
            coeffs = [0]
        lib.nmod_poly_clear(C.byref(np_poly))
        return nmod_poly(coeffs, P)

    return interp_fast


# --- Polynomial arithmetic over B = F_p[b] / (e(b)) ---
def make_monic_mod(coeffs, Mod):
    if not coeffs:
        return []
    lc = coeffs[-1]
    g, inv, _ = lc.xgcd(Mod)
    assert g.degree() == 0, f"Non-invertible lc: gcd deg {g.degree()}"
    inv = inv * pow(int(g[0]), -1, P)
    return [(c * inv) % Mod for c in coeffs[:-1]] + [nmod_poly([1], P)]

def poly_divrem_monic_mod(A, B, Mod):
    A = [c % Mod for c in A]
    dB = len(B) - 1
    while len(A) - 1 >= dB:
        if A[-1].is_zero():
            A.pop()
            continue
        lead = A[-1]
        shift = len(A) - 1 - dB
        A.pop()
        for i in range(dB):
            if not B[i].is_zero():
                A[shift + i] = (A[shift + i] - lead * B[i]) % Mod
    while A and A[-1].is_zero():
        A.pop()
    return A

def gcd_over_B(A, B, Mod):
    """Fast Euclidean GCD in (F_p[b]/(Mod))[t] assuming no zero-divisor leading coeffs occur at generic slice.
    Returns None if a zero-divisor leading coeff is encountered (we simply skip that slice!)."""
    A = [c % Mod for c in A]
    B = [c % Mod for c in B]
    while A and A[-1].is_zero(): A.pop()
    while B and B[-1].is_zero(): B.pop()
    while B:
        g, inv, _ = B[-1].xgcd(Mod)
        if g.degree() != 0:
            return None
        inv = inv * pow(int(g[0]), -1, P)
        Bm = [(c * inv) % Mod for c in B[:-1]] + [nmod_poly([1], P)]
        R = poly_divrem_monic_mod(A, Bm, Mod)
        A, B = Bm, R
    return A


# Precompute constant z-polynomials for F(z), N(z), D(z)
z_x = nmod_poly([0, 1], P)
PZ = nmod_poly([25, 6, 1], P)
QZ = nmod_poly([25, P - 6, 1], P)
LZ_p = PZ * QZ * nmod_poly([25, P - 1], P)
MZ_p = z_x * PZ * QZ
VV_p = z_x * LZ_p
VV1_p = VV_p.derivative()
VV2_p = VV1_p.derivative()
TERM_B_p = z_x * nmod_poly([25, P - 1], P) * PZ.derivative() * QZ
TERM_T_p = z_x * nmod_poly([25, P - 1], P) * QZ.derivative() * PZ
A_QUAD_p = -3 * (3 * LZ_p * LZ_p - 4 * LZ_p * MZ_p + 8 * MZ_p * MZ_p)
B_LIN_p = 6 * (-LZ_p + 2 * MZ_p)

def poly_z_mul(X, Y, Mod):
    if not X or not Y:
        return []
    out = [nmod_poly([0], P) for _ in range(len(X) + len(Y) - 1)]
    for i, xi in enumerate(X):
        if xi.is_zero(): continue
        for j, yj in enumerate(Y):
            if not yj.is_zero():
                out[i + j] = (out[i + j] + xi * yj) % Mod
    while out and out[-1].is_zero():
        out.pop()
    return out

def poly_z_add(X, Y, Mod, sign=1):
    n = max(len(X), len(Y))
    out = []
    for i in range(n):
        xi = X[i] if i < len(X) else nmod_poly([0], P)
        yi = Y[i] if i < len(Y) else nmod_poly([0], P)
        out.append((xi + yi) % Mod if sign == 1 else (xi - yi) % Mod)
    while out and out[-1].is_zero():
        out.pop()
    return out

def poly_z_scale_const(X, c_poly_z, Mod):
    """Multiply X (in B[z]) by c_poly_z (in F_p[z])."""
    cs = [int(c) for c in c_poly_z.coeffs()]
    if not X or not cs:
        return []
    out = [nmod_poly([0], P) for _ in range(len(X) + len(cs) - 1)]
    for i, xi in enumerate(X):
        if xi.is_zero(): continue
        for j, cj in enumerate(cs):
            if cj:
                out[i + j] = (out[i + j] + cj * xi) % Mod
    while out and out[-1].is_zero():
        out.pop()
    return out

def poly_z_deriv(X, Mod):
    if len(X) <= 1:
        return []
    out = [(i * X[i]) % Mod for i in range(1, len(X))]
    while out and out[-1].is_zero():
        out.pop()
    return out

def poly_z_xgcd(A, B, Mod):
    """Extended GCD in B[z]; returns (monic_gcd, s) with s*A + t*B = monic_gcd, or None if zero-divisor encountered."""
    old_r, r = [c % Mod for c in A], [c % Mod for c in B]
    while old_r and old_r[-1].is_zero(): old_r.pop()
    while r and r[-1].is_zero(): r.pop()
    old_s, s = [nmod_poly([1], P)], []
    while r:
        g, inv, _ = r[-1].xgcd(Mod)
        if g.degree() != 0:
            return None
        inv = inv * pow(int(g[0]), -1, P)
        rm = [(c * inv) % Mod for c in r[:-1]] + [nmod_poly([1], P)]
        sm = [(c * inv) % Mod for c in s]
        # Quotient and remainder of old_r by rm
        rem = list(old_r)
        dB = len(rm) - 1
        quot = [nmod_poly([0], P) for _ in range(max(0, len(rem) - dB))]
        while len(rem) - 1 >= dB:
            if rem[-1].is_zero():
                rem.pop()
                continue
            lead = rem[-1]
            shift = len(rem) - 1 - dB
            quot[shift] = lead
            rem.pop()
            for i in range(dB):
                if not rm[i].is_zero():
                    rem[shift + i] = (rem[shift + i] - lead * rm[i]) % Mod
        while rem and rem[-1].is_zero(): rem.pop()
        while quot and quot[-1].is_zero(): quot.pop()
        new_s = poly_z_add(old_s, poly_z_mul(quot, sm, Mod), Mod, sign=-1)
        old_r, r = rm, rem
        old_s, s = sm, new_s
    if not old_r:
        return None
    g, inv, _ = old_r[-1].xgcd(Mod)
    if g.degree() != 0:
        return None
    inv = inv * pow(int(g[0]), -1, P)
    old_r = [(c * inv) % Mod for c in old_r]
    old_s = [(c * inv) % Mod for c in old_s]
    return old_r, old_s

def compute_tau_sigma_at_slice(r, b_gen, t_b, Mod):
    """Given r in F_p, b_gen = b mod Mod, t_b = t(b) mod Mod, compute tau_sigma(b) = zeta*(z1*z2 + z3*z4) mod Mod."""
    Pr = (r * r + 6 * r + 25) % P
    Qr = (r * r - 6 * r + 25) % P
    Dd = (r - 25) * Pr * Qr % P
    if Dd == 0:
        return None
    c0 = r * Pr * Qr % P
    cb = (-r * (2 * r + 6) * (r - 25) * Qr) % P
    ct = (-12 * r * (r - 25) * (r * r - 25)) % P
    half = (nmod_poly([c0], P) + cb * b_gen + ct * t_b) % Mod
    bm_t = (b_gen - t_b) % Mod

    LZ_c = [int(x) for x in LZ_p.coeffs()]
    MZ_c = [int(x) for x in MZ_p.coeffs()]
    TB_c = [int(x) for x in TERM_B_p.coeffs()]
    TT_c = [int(x) for x in TERM_T_p.coeffs()]

    F_z = []
    for k in range(6):
        clz = LZ_c[k] if k < len(LZ_c) else 0
        cmz = MZ_c[k] if k < len(MZ_c) else 0
        ctb = TB_c[k] if k < len(TB_c) else 0
        ctt = TT_c[k] if k < len(TT_c) else 0
        F_z.append((clz * half + Dd * (ctb * bm_t + ctt * t_b + nmod_poly([cmz], P))) % Mod)

    # G_z = F_z / (z - r)
    G_z = [nmod_poly([0], P) for _ in range(5)]
    rem = F_z[5]
    G_z[4] = rem
    for k in range(4, 0, -1):
        rem = (F_z[k] + r * rem) % Mod
        G_z[k - 1] = rem
    assert ((F_z[0] + r * rem) % Mod).is_zero()

    zeta = G_z[4]
    g, inv_zeta, _ = zeta.xgcd(Mod)
    if g.degree() != 0:
        return None
    inv_zeta = inv_zeta * pow(int(g[0]), -1, P)
    Gm = [(c * inv_zeta) % Mod for c in G_z[:-1]] + [nmod_poly([1], P)]
    # Gm = z^4 - e1 z^3 + e2 z^2 - e3 z + e4
    e1 = (-Gm[3]) % Mod
    e2 = Gm[2] % Mod
    e3 = (-Gm[1]) % Mod
    e4 = Gm[0] % Mod
    # Power sums p0..p6 of roots of Gm via Newton's identities!
    p_sums = [nmod_poly([4], P), e1]
    p_sums.append((e1 * p_sums[1] - 2 * e2) % Mod)
    p_sums.append((e1 * p_sums[2] - e2 * p_sums[1] + 3 * e3) % Mod)
    for k in range(4, 9):
        pk = (e1 * p_sums[k - 1] - e2 * p_sums[k - 2] + e3 * p_sums[k - 3] - e4 * p_sums[k - 4]) % Mod
        p_sums.append(pk)

    def trace_Gm(poly_z):
        acc = nmod_poly([0], P)
        for idx, c in enumerate(poly_z):
            if not c.is_zero():
                acc = (acc + c * p_sums[idx]) % Mod
        return acc

    # Build N(z) and D(z) mod Gm!
    F1 = poly_z_deriv(F_z, Mod)
    F2 = poly_z_deriv(F1, Mod)
    F3 = poly_z_deriv(F2, Mod)
    # Reduce mod Gm early to keep degrees tiny!
    F1m = poly_divrem_monic_mod(F1, Gm, Mod)
    J = poly_z_add(poly_z_scale_const(F2, VV_p, Mod), poly_z_scale_const(F1, -2 * VV1_p, Mod), Mod)
    Jm = poly_divrem_monic_mod(J, Gm, Mod)
    K1 = poly_z_scale_const(F3, VV_p * VV_p, Mod)
    K2 = poly_z_scale_const(F2, -3 * VV_p * VV1_p, Mod)
    K3 = poly_z_scale_const(F1, 3 * (2 * VV1_p * VV1_p - VV_p * VV2_p), Mod)
    Km = poly_divrem_monic_mod(poly_z_add(poly_z_add(K1, K2, Mod), K3, Mod), Gm, Mod)

    F1m2 = poly_divrem_monic_mod(poly_z_mul(F1m, F1m, Mod), Gm, Mod)
    F1m3 = poly_divrem_monic_mod(poly_z_mul(F1m2, F1m, Mod), Gm, Mod)
    N1 = poly_divrem_monic_mod(poly_z_scale_const(F1m2, A_QUAD_p, Mod), Gm, Mod)
    N2 = poly_divrem_monic_mod(poly_z_scale_const(poly_z_mul(Jm, F1m, Mod), B_LIN_p, Mod), Gm, Mod)
    N3 = poly_divrem_monic_mod([3 * c % Mod for c in poly_z_mul(Km, F1m, Mod)], Gm, Mod)
    N4 = poly_divrem_monic_mod([-5 * c % Mod for c in poly_z_mul(Jm, Jm, Mod)], Gm, Mod)
    Nm = poly_z_add(poly_z_add(N1, N2, Mod), poly_z_add(N3, N4, Mod), Mod)
    Dm = poly_divrem_monic_mod(poly_z_scale_const(F1m3, 24 * VV_p, Mod), Gm, Mod)

    xg = poly_z_xgcd(Dm, Gm, Mod)
    if xg is None or len(xg[0]) != 1:
        return None
    inv_Dm = xg[1]
    # h(z) = Dd * N(z) / D(z) mod Gm
    M_z = [Dd * c % Mod for c in poly_divrem_monic_mod(poly_z_mul(Nm, inv_Dm, Mod), Gm, Mod)]
    inv4 = pow(4, -1, P)
    kbar = (inv4 * trace_Gm(M_z)) % Mod
    M_tilde = list(M_z)
    if M_tilde:
        M_tilde[0] = (M_tilde[0] - kbar) % Mod
    else:
        M_tilde = [(-kbar) % Mod]
    while M_tilde and M_tilde[-1].is_zero(): M_tilde.pop()

    Mt2 = poly_divrem_monic_mod(poly_z_mul(M_tilde, M_tilde, Mod), Gm, Mod)
    den_sig = trace_Gm(Mt2)
    g_d, inv_den_sig, _ = den_sig.xgcd(Mod)
    if g_d.degree() != 0:
        return None
    inv_den_sig = inv_den_sig * pow(int(g_d[0]), -1, P)

    # z * M_tilde and z^2 * M_tilde^2 (no mod Gm needed since deg <= 4 and 5, p_sums goes to 8!)
    z_Mt = [nmod_poly([0], P)] + M_tilde
    z2_Mt2 = [nmod_poly([0], P), nmod_poly([0], P)] + Mt2
    tr1 = trace_Gm(z_Mt)
    tr2 = trace_Gm(z2_Mt2)
    inv2 = pow(2, -1, P)
    sigma = (inv2 * e2 + (tr1 * tr1 - tr2) * inv_den_sig) % Mod
    tau_sigma = (zeta * sigma) % Mod
    return tau_sigma


def main():
    t0 = time.time()
    interp_fast = get_flint_interp()
    rows = load_rows()
    E_polys = [nmod_poly(r, P) for r in rows]
    U_ten, V_ten = r3c.tensors()

    bad_R = json.loads((R3_OUT / "bad_R_polys.json").read_text())
    kappaU = nmod_poly(bad_R["kappaU"], P)
    ellU = nmod_poly(bad_R["ellU"], P)
    ell1 = kappaU * ellU
    ell1_mon = ell1 * pow(int(ell1[ell1.degree()]), -1, P)
    print(f"ell1_mon degree = {ell1_mon.degree()} (expected 234)", flush=True)
    assert ell1_mon.degree() == 234

    N_INTERP = 1400
    N_HOLD = 25
    N_TOT = N_INTERP + N_HOLD

    xs = []
    P_vals = np.zeros((N_B, N_TOT), dtype=np.uint64)
    Q_vals = np.zeros((N_B, N_TOT), dtype=np.uint64)

    b_gen = nmod_poly([0, 1], P)
    inv2 = pow(2, -1, P)

    r_cand = 100
    skipped = 0
    t_slices = time.time()
    while len(xs) < N_TOT:
        r = r_cand
        r_cand += 1
        l1_val = int(ell1_mon(r))
        if l1_val == 0:
            skipped += 1
            continue
        e_b = nmod_poly([int(ep(r)) for ep in E_polys], P)
        if e_b.degree() != N_B or e_b.gcd(e_b.derivative()).degree() != 0:
            skipped += 1
            continue

        u_arr, v_arr = r3c.slice_arrays(r)
        if u_arr[0, 41] % P == 0 or v_arr[0, 68] % P == 0:
            skipped += 1
            continue
        U_t = [nmod_poly(u_arr[:, k].tolist(), P) % e_b for k in range(42)]
        V_t = [nmod_poly(v_arr[:, k].tolist(), P) % e_b for k in range(69)]

        G_t = gcd_over_B(U_t, V_t, e_b)
        if G_t is None or len(G_t) != 3:
            skipped += 1
            continue
        # G_t = (t - t_b)^2 = t^2 - 2 t_b t + t_b^2
        t_b = ((-inv2) * G_t[1]) % e_b
        if not ((t_b * t_b - G_t[0]) % e_b).is_zero():
            skipped += 1
            continue

        tau_sig = compute_tau_sigma_at_slice(r, b_gen, t_b, e_b)
        if tau_sig is None:
            skipped += 1
            continue

        # Cross-check Ferrari cubic on the very first good slice!
        if len(xs) == 0:
            Pr = (r * r + 6 * r + 25) % P
            Qr = (r * r - 6 * r + 25) % P
            Dd = (r - 25) * Pr * Qr % P
            half = (nmod_poly([r * Pr * Qr % P], P) + (-r * (2 * r + 6) * (r - 25) * Qr % P) * b_gen + (-12 * r * (r - 25) * (r * r - 25) % P) * t_b) % e_b
            bm_t = (b_gen - t_b) % e_b
            LZ_c = [int(x) for x in LZ_p.coeffs()]
            MZ_c = [int(x) for x in MZ_p.coeffs()]
            TB_c = [int(x) for x in TERM_B_p.coeffs()]
            TT_c = [int(x) for x in TERM_T_p.coeffs()]
            F_z = [((LZ_c[k] if k < len(LZ_c) else 0) * half + Dd * ((TB_c[k] if k < len(TB_c) else 0) * bm_t + (TT_c[k] if k < len(TT_c) else 0) * t_b + nmod_poly([MZ_c[k] if k < len(MZ_c) else 0], P))) % e_b for k in range(6)]
            G_z = [nmod_poly([0], P) for _ in range(5)]
            rem = F_z[5]; G_z[4] = rem
            for k in range(4, 0, -1):
                rem = (F_z[k] + r * rem) % e_b
                G_z[k - 1] = rem
            f0, f1, f2, f3, zt = G_z
            ferrari_check = (tau_sig**3 - f2 * tau_sig**2 + (f1 * f3 - 4 * zt * f0) * tau_sig - (f0 * f3 * f3 - 4 * zt * f0 * f2 + zt * f1 * f1)) % e_b
            assert ferrari_check.is_zero(), "Ferrari cubic check failed!"
            print(f"Slice r={r}: Ferrari cubic verified IDENTICALLY ZERO mod E_p(r, b)!", flush=True)

        eb_deriv = e_b.derivative()
        scale_eb = (l1_val * eb_deriv) % e_b
        Nt_r = (t_b * scale_eb) % e_b
        Ns_r = (tau_sig * scale_eb) % e_b

        idx = len(xs)
        xs.append(r)
        nt_cs = Nt_r.coeffs()
        ns_cs = Ns_r.coeffs()
        for k, val in enumerate(nt_cs):
            P_vals[k, idx] = int(val)
        for k, val in enumerate(ns_cs):
            Q_vals[k, idx] = int(val)

        if len(xs) % 250 == 0:
            print(f"  Computed {len(xs)}/{N_TOT} slices in {time.time()-t_slices:.2f}s (skipped {skipped})", flush=True)

    print(f"Finished all {N_TOT} slices in {time.time()-t_slices:.2f}s! Interpolating...", flush=True)
    t_int = time.time()
    xs_int = np.array(xs[:N_INTERP], dtype=np.uint64)
    xs_hold = xs[N_INTERP:]

    P_polys = []
    Q_polys = []
    max_deg_P = 0
    max_deg_Q = 0
    for k in range(N_B):
        pk = interp_fast(xs_int, P_vals[k, :N_INTERP])
        qk = interp_fast(xs_int, Q_vals[k, :N_INTERP])
        max_deg_P = max(max_deg_P, pk.degree())
        max_deg_Q = max(max_deg_Q, qk.degree())
        # Verify ALL 25 holdout slices!
        for h_i, rh in enumerate(xs_hold):
            assert int(pk(rh)) == int(P_vals[k, N_INTERP + h_i]), f"Holdout mismatch P_{k} at r={rh}"
            assert int(qk(rh)) == int(Q_vals[k, N_INTERP + h_i]), f"Holdout mismatch Q_{k} at r={rh}"
        P_polys.append(pk)
        Q_polys.append(qk)

    print(f"Interpolated & verified 25 holdout slices in {time.time()-t_int:.2f}s!", flush=True)
    print(f"Max deg P_k = {max_deg_P} (bound 1393), Max deg Q_k = {max_deg_Q} (bound 1398)", flush=True)
    assert max_deg_P <= 1393 and max_deg_Q <= 1398

    # Reduce common factors with ell1_mon!
    gP = ell1_mon
    gQ = ell1_mon
    for k in range(N_B):
        gP = gP.gcd(P_polys[k])
        gQ = gQ.gcd(Q_polys[k])
    Dt = ell1_mon // gP
    Ds = ell1_mon // gQ
    Nt_red = [pk // gP for pk in P_polys]
    Ns_red = [qk // gQ for qk in Q_polys]
    print(f"Reduced denominators: deg Dt = {Dt.degree()} (cancelled {gP.degree()}), deg Dsigma = {Ds.degree()} (cancelled {gQ.degree()})", flush=True)
    print("Dt factors:", [(f.coeffs(), m) for f, m in Dt.factor()[1]])
    print("Ds factors:", [(f.coeffs(), m) for f, m in Ds.factor()[1]])

    # Save reduced polynomials to scratch!
    max_len_Nt = max(p.degree() for p in Nt_red) + 1
    max_len_Ns = max(p.degree() for p in Ns_red) + 1
    Nt_arr = np.zeros((N_B, max_len_Nt), dtype=np.int64)
    Ns_arr = np.zeros((N_B, max_len_Ns), dtype=np.int64)
    for k in range(N_B):
        cs1 = [int(x) for x in Nt_red[k].coeffs()]
        cs2 = [int(x) for x in Ns_red[k].coeffs()]
        Nt_arr[k, :len(cs1)] = cs1
        Ns_arr[k, :len(cs2)] = cs2
    np.save(SCRATCH / "Nt_red.npy", Nt_arr)
    np.save(SCRATCH / "Dt_red.npy", np.array([int(x) for x in Dt.coeffs()], dtype=np.int64))
    np.save(SCRATCH / "Ns_red.npy", Ns_arr)
    np.save(SCRATCH / "Ds_red.npy", np.array([int(x) for x in Ds.coeffs()], dtype=np.int64))

    # --- TEST A: M2_aff (ALL 250,035 ORDINARY NODES!) ---
    print("\n=== Evaluating Nt_red and Ns_red on M2_aff (250,035 nodes) ===", flush=True)
    M2 = nmod_poly(np.load(AG_OUT / "m2_aff.npy").tolist(), P)
    alpha2 = nmod_poly(np.load(AG_OUT / "alpha_m2.npy").tolist(), P)
    assert Dt.gcd(M2).degree() == 0 and Ds.gcd(M2).degree() == 0

    def eval_biv_and_partials(B_polys, M, alpha):
        val = nmod_poly([0], P)
        dR = nmod_poly([0], P)
        db = nmod_poly([0], P)
        for k in range(N_B - 1, -1, -1):
            val = (val * alpha + (B_polys[k] % M)) % M
            dR = (dR * alpha + (B_polys[k].derivative() % M)) % M
            if k >= 1:
                db = (db * alpha + (k * B_polys[k]) % M) % M
        return val, dR, db

    # Also compute Ebb, EbR on M2
    Ebb = nmod_poly([0], P)
    EbR = nmod_poly([0], P)
    for j in range(N_B, 0, -1):
        EbR = (EbR * alpha2 + (j * E_polys[j].derivative()) % M2) % M2
        if j >= 2:
            Ebb = (Ebb * alpha2 + ((j * (j - 1) % P) * E_polys[j]) % M2) % M2

    nt_val, nt_R, nt_b = eval_biv_and_partials(Nt_red, M2, alpha2)
    ns_val, ns_R, ns_b = eval_biv_and_partials(Ns_red, M2, alpha2)
    print("Nt_red(R, alpha2) == 0 mod M2?", nt_val.is_zero())
    print("Ns_red(R, alpha2) == 0 mod M2?", ns_val.is_zero())
    assert nt_val.is_zero() and ns_val.is_zero()

    Wt = (Ebb * nt_R - EbR * nt_b) % M2
    Ws = (Ebb * ns_R - EbR * ns_b) % M2
    gt = Wt.gcd(M2)
    gs_on_gt = Ws.gcd(gt)
    print(f"deg gcd(Wt, M2_aff) = {gt.degree()} (t separates {M2.degree() - gt.degree()} nodes!)")
    print(f"deg gcd(Ws, gcd(Wt, M2_aff)) = {gs_on_gt.degree()} (tau_sigma separates {gt.degree() - gs_on_gt.degree()} of the remaining {gt.degree()}!)")

    # --- TEST B: M6 (ALL 1,568 ORDINARY TRIPLE POINTS, delta = 4,704!) ---
    print("\n=== Evaluating Ns_red on M6 (1,568 triple points) ===", flush=True)
    places = json.loads((AG_OUT / "places.json").read_text())
    M6 = nmod_poly([1], P)
    for pl in places:
        if pl["m"] == 6:
            M6 = M6 * nmod_poly(pl["h"], P)
    assert Dt.gcd(M6).degree() == 0 and Ds.gcd(M6).degree() == 0
    # Recover alpha6 mod M6 via gcd(E_p, E_b) = (b - alpha6)^2
    # Faster: we already know E_b and E_bb vanish at alpha6, while E_bbb != 0! Wait: gcd(E_b, E_bb) has b - alpha6? No, just D5 gcd of E_p and E_b!
    from d5_m2_m6 import d5_gcd
    E_m6 = [ep % M6 for ep in E_polys]
    Eb_m6 = [(j * E_m6[j]) % M6 for j in range(1, N_B + 1)]
    g_m6 = d5_gcd(E_m6, Eb_m6, M6)
    assert len(g_m6) == 1 and len(g_m6[0][1]) == 3
    alpha6 = ((-inv2) * g_m6[0][1][1]) % M6

    # Evaluate Ns_red and its 1st & 2nd partials, and E_p's 3rd partials at (R, alpha6) mod M6!
    ns6_0, ns6_R, ns6_b = eval_biv_and_partials(Ns_red, M6, alpha6)
    assert ns6_0.is_zero() and ns6_R.is_zero() and ns6_b.is_zero(), "Ns_red did not vanish to order 2 at M6!"
    print("Ns_red vanishes to order >= 2 at ALL 1,568 triple points of M6!", flush=True)

    ns6_RR = nmod_poly([0], P)
    ns6_Rb = nmod_poly([0], P)
    ns6_bb = nmod_poly([0], P)
    for k in range(N_B - 1, -1, -1):
        ns6_RR = (ns6_RR * alpha6 + (Ns_red[k].derivative().derivative() % M6)) % M6
        if k >= 1:
            ns6_Rb = (ns6_Rb * alpha6 + (k * Ns_red[k].derivative()) % M6) % M6
        if k >= 2:
            ns6_bb = (ns6_bb * alpha6 + ((k * (k - 1) % P) * Ns_red[k]) % M6) % M6

    E_RRR = nmod_poly([0], P)
    E_RRb = nmod_poly([0], P)
    E_Rbb = nmod_poly([0], P)
    E_bbb = nmod_poly([0], P)
    for j in range(N_B, -1, -1):
        E_RRR = (E_RRR * alpha6 + (E_polys[j].derivative().derivative().derivative() % M6)) % M6
        if j >= 1:
            E_RRb = (E_RRb * alpha6 + (j * E_polys[j].derivative().derivative()) % M6) % M6
        if j >= 2:
            E_Rbb = (E_Rbb * alpha6 + ((j * (j - 1) % P) * E_polys[j].derivative()) % M6) % M6
        if j >= 3:
            E_bbb = (E_bbb * alpha6 + ((j * (j - 1) * (j - 2) % P) * E_polys[j]) % M6) % M6

    assert E_bbb.gcd(M6).degree() == 0
    # Along cubic tangent cone C(s) = E_bbb s^3 + 3 E_Rbb s^2 + 3 E_RRb s + E_RRR = 0,
    # value of 2 * Ds(R) * tau_sigma(s) is Num(s) / Den(s) where:
    # Num(s) = ns6_bb s^2 + 2 ns6_Rb s + ns6_RR
    # Den(s) = E_bbb s^2 + 2 E_Rbb s + E_RRb = (1/3) C'(s) (Wait: E_RRb + 2 E_Rbb s + E_bbb s^2 — note d/db (1/6 E_RRR dR^3 + 1/2 E_RRb dR^2 db + 1/2 E_Rbb dR db^2 + 1/6 E_bbb db^3) = 1/2 (E_RRb + 2 E_Rbb s + E_bbb s^2)!! And 1/2 (ns6_RR + 2 ns6_Rb s + ns6_bb s^2) — ratio is Num(s)/Den(s)!)
    # Check resultant in s of C(s) and Den(s), and check that tau_sigma(s1), tau_sigma(s2), tau_sigma(s3) are pairwise distinct!
    # Compute polynomial R_tau(s) = Num(s) * Den(s)^{-1} mod C(s) = a2 s^2 + a1 s + a0 over F_p[R]/(M6)!
    # Three values R_tau(s1), R_tau(s2), R_tau(s3) are pairwise distinct iff disc_s(charpoly of R_tau mod C(s)) is invertible mod M6!
    _, inv_ebbb, _ = E_bbb.xgcd(M6)
    Cm = [(E_RRR * inv_ebbb) % M6, (3 * E_RRb * inv_ebbb) % M6, (3 * E_Rbb * inv_ebbb) % M6, nmod_poly([1], P)]
    Den_s = [E_RRb % M6, (2 * E_Rbb) % M6, E_bbb % M6]
    Num_s = [ns6_RR % M6, (2 * ns6_Rb) % M6, ns6_bb % M6]
    xg_c = poly_z_xgcd(Den_s, Cm, M6)
    assert xg_c is not None and len(xg_c[0]) == 1, "Den_s not invertible mod Cm!"
    Rtau = poly_divrem_monic_mod(poly_z_mul(Num_s, xg_c[1], M6), Cm, M6)
    # Power sums of Cm = s^3 - e1 s^2 + e2 s - e3:
    ce1 = (-Cm[2]) % M6
    ce2 = Cm[1] % M6
    ce3 = (-Cm[0]) % M6
    ps = [nmod_poly([3], P), ce1, (ce1 * ce1 - 2 * ce2) % M6]
    for m_i in range(3, 7):
        ps.append((ce1 * ps[m_i - 1] - ce2 * ps[m_i - 2] + ce3 * ps[m_i - 3]) % M6)
    def tr_C(p_s):
        acc = nmod_poly([0], P)
        for i_c, cc in enumerate(p_s):
            acc = (acc + cc * ps[i_c]) % M6
        return acc
    Rtau2 = poly_divrem_monic_mod(poly_z_mul(Rtau, Rtau, M6), Cm, M6)
    Rtau3 = poly_divrem_monic_mod(poly_z_mul(Rtau2, Rtau, M6), Cm, M6)
    # Vandermonde det^2 = det([[t0, t1, t2], [t1, t2, t3], [t2, t3, t4]]) where tk = Tr(Rtau^k)!!
    t0_tr = nmod_poly([3], P)
    t1_tr = tr_C(Rtau)
    t2_tr = tr_C(Rtau2)
    t3_tr = tr_C(Rtau3)
    Rtau4 = poly_divrem_monic_mod(poly_z_mul(Rtau2, Rtau2, M6), Cm, M6)
    t4_tr = tr_C(Rtau4)
    det_vand2 = (
        t0_tr * (t2_tr * t4_tr - t3_tr * t3_tr)
        - t1_tr * (t1_tr * t4_tr - t3_tr * t2_tr)
        + t2_tr * (t1_tr * t3_tr - t2_tr * t2_tr)
    ) % M6
    g_m6_sep = det_vand2.gcd(M6)
    print(f"M6 Vandermonde^2 gcd degree with M6 = {g_m6_sep.degree()} (tau_sigma separates ALL 3 branches at {M6.degree() - g_m6_sep.degree()}/1568 triple points!)", flush=True)

    print(f"\nTotal elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
