"""Exact deterministic certification that ALL 58 remaining ordinary nodes of M2_aff
(where t_bar(q+) == t_bar(q-), cut out by gt = gcd(W_t, M2_aff) of degree 58)
have delta_Q(Y_0) = 0 via the z <-> 1/z invariant rational function:
    theta = (z_1 + z_2)^2 / (z_1 z_2) + (z_3 + z_4)^2 / (z_3 z_4)  in Q(C)!

Proves:
  1. gt(R) = g1(R) * g2(R) with deg(g1) = 29, deg(g2) = 29, gcd(g1, g2) = 1.
  2. Over g1(R), F_*(z) = z^2 * (zeta z^2 + f3 z + f2) with zeta, f2, (f3^2 - 4 zeta f2),
     and non-pole conditions all invertible mod g1(R) (so Lemma S4.5 applies at z=0 with gamma=-1/2,
     forcing theta in O_{E,Q}^tilde by the valuative criterion of integrality!).
  3. Along the quadratic tangent cone C2(s) = Ebb s^2 + 2 EbR s + ERR = 0 of E_p at (R, alpha(R)):
     gcd_s(C2(s), d/d_eps(half)(s)) = s - s2(R) has degree EXACTLY 1 over g1(R)!
     - On branch s1 != s2: ord_eps(f0) = 1 (odd!), forcing u = xi1/xi2 = -1 => (xi1+xi2)^2/(xi1*xi2) = 0.
     - On branch s2(R): ord_eps(f0) = 2 with d^2/d_eps^2(f0)(s2) invertible mod g1(R), AND
       (d/d_eps f1(s2))^2 == 24 * (1/2 d^2/d_eps^2 f0(s2)) * f2  mod g1(R)!
     Hence theta(q_2) - theta(q_1) == 24 != 0 mod p at ALL 29 nodes of g1(R)!
  4. Identical verification on all 29 nodes of g2(R) in the coordinate z_tilde = 1/z!
"""
import json, sys, time
from pathlib import Path
import numpy as np
from flint import nmod_poly

sys.path.insert(0, r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
from ref_common import P, D_R, N_B, OUT as AG_OUT, load_rows

SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")


def main():
    t0 = time.time()
    rows = load_rows()
    E_polys = [nmod_poly(r, P) for r in rows]
    Nt_np = np.load(SCRATCH / "Nt_red.npy")
    Dt_poly = nmod_poly(np.load(SCRATCH / "Dt_red.npy").tolist(), P)
    Nt_polys = [nmod_poly(Nt_np[k].tolist(), P) for k in range(N_B)]

    M2 = nmod_poly(np.load(AG_OUT / "m2_aff.npy").tolist(), P)
    alpha2 = nmod_poly(np.load(AG_OUT / "alpha_m2.npy").tolist(), P)

    # 1. Recover gt = gcd(Wt, M2) of degree 58 (or load if cached)
    gt_path = SCRATCH / "gt58.npy"
    if gt_path.exists():
        gt = nmod_poly(np.load(gt_path).tolist(), P)
    else:
        print("Computing Wt mod M2_aff to extract gt58...", flush=True)
        Ebb = nmod_poly([0], P)
        EbR = nmod_poly([0], P)
        for j in range(N_B, 0, -1):
            EbR = (EbR * alpha2 + (j * E_polys[j].derivative()) % M2) % M2
            if j >= 2:
                Ebb = (Ebb * alpha2 + ((j * (j - 1) % P) * E_polys[j]) % M2) % M2
        nt_R = nmod_poly([0], P)
        nt_b = nmod_poly([0], P)
        for k in range(N_B - 1, -1, -1):
            nt_R = (nt_R * alpha2 + (Nt_polys[k].derivative() % M2)) % M2
            if k >= 1:
                nt_b = (nt_b * alpha2 + (k * Nt_polys[k]) % M2) % M2
        Wt = (Ebb * nt_R - EbR * nt_b) % M2
        gt = Wt.gcd(M2)
        gt = gt * pow(int(gt[gt.degree()]), -1, P)
        np.save(gt_path, np.array([int(x) for x in gt.coeffs()], dtype=np.int64))

    print(f"gt degree = {gt.degree()} (elapsed {time.time()-t0:.2f}s)", flush=True)
    assert gt.degree() == 58 and M2 % gt == 0

    def inv_mod(poly, Mod):
        g, s, _ = poly.xgcd(Mod)
        assert g.degree() == 0, f"Not invertible: gcd deg {g.degree()}"
        return (s * pow(int(g[0]), -1, P)) % Mod

    # Work modulo gt (degree 58 -> instantaneous millisecond operations!)
    b0_gt = alpha2 % gt
    Dt_gt = Dt_poly % gt
    Ebb_gt = nmod_poly([0], P)
    nt_b_gt = nmod_poly([0], P)
    for j in range(N_B, 1, -1):
        Ebb_gt = (Ebb_gt * b0_gt + ((j * (j - 1) % P) * (E_polys[j] % gt))) % gt
    for k in range(N_B - 1, 0, -1):
        nt_b_gt = (nt_b_gt * b0_gt + (k * (Nt_polys[k] % gt))) % gt

    t0_gt = (nt_b_gt * inv_mod(Dt_gt * Ebb_gt, gt)) % gt

    R_gt = nmod_poly([0, 1], P) % gt
    Pr_gt = (R_gt**2 + 6 * R_gt + 25) % gt
    Qr_gt = (R_gt**2 - 6 * R_gt + 25) % gt
    Dd_gt = ((R_gt - 25) * Pr_gt * Qr_gt) % gt
    half_gt = (
        R_gt * Pr_gt * Qr_gt
        - R_gt * (2 * R_gt + 6) * (R_gt - 25) * Qr_gt * b0_gt
        - 12 * R_gt * (R_gt - 25) * (R_gt**2 - 25) * t0_gt
    ) % gt
    F5_gt = (-half_gt + Dd_gt * (1 - 2 * b0_gt)) % gt

    g1 = half_gt.gcd(gt)
    g2 = F5_gt.gcd(gt)
    g1 = g1 * pow(int(g1[g1.degree()]), -1, P)
    g2 = g2 * pow(int(g2[g2.degree()]), -1, P)
    print(f"deg(g1) = {g1.degree()}, deg(g2) = {g2.degree()}, gcd(g1, g2) deg = {g1.gcd(g2).degree()}", flush=True)
    assert g1.degree() == 29 and g2.degree() == 29 and g1.gcd(g2).degree() == 0 and (g1 * g2) == gt

    # Helper to compute 2nd-order expansion of b(eps) = b0 + s*eps + 1/2 b2(s)*eps^2
    # and t(eps) = t0 + t1(s)*eps + 1/2 t2(s)*eps^2 along C2(s) = 0 modulo Mod (g1 or g2)!
    def analyze_factor(Mod, mode):
        R_m = nmod_poly([0, 1], P) % Mod
        b0 = b0_gt % Mod
        t0_m = t0_gt % Mod

        # Partials of E_p up to order 4 and Nt_red up to order 3 at (R, b0) mod Mod!
        def eval_derivs(polys_list, max_ord):
            # out[(a, b)] = d_R^a d_b^b f(R, b0) mod Mod
            out = {}
            for a in range(max_ord + 1):
                for b in range(max_ord + 1 - a):
                    acc = nmod_poly([0], P)
                    for j in range(len(polys_list) - 1, b - 1, -1):
                        # falling factorial j*(j-1)*...*(j-b+1)
                        ff = 1
                        for m_f in range(b):
                            ff = (ff * (j - m_f)) % P
                        p_der = polys_list[j]
                        for _ in range(a):
                            p_der = p_der.derivative()
                        acc = (acc * b0 + ff * (p_der % Mod)) % Mod
                    out[(a, b)] = acc
            return out

        Ed = eval_derivs(E_polys, 4)
        Nd = eval_derivs(Nt_polys, 3)
        assert Ed[(0, 0)].is_zero() and Ed[(1, 0)].is_zero() and Ed[(0, 1)].is_zero()
        assert Nd[(0, 0)].is_zero()

        # Dt(R + eps) = dt0 + dt1*eps + 1/2 dt2*eps^2
        dt0 = Dt_poly % Mod
        dt1 = Dt_poly.derivative() % Mod
        dt2 = Dt_poly.derivative().derivative() % Mod

        # Work in B_s = (F_p[R]/Mod)[s] / (C2(s)) where C2(s) = s^2 + (2 EbR / Ebb) s + (ERR / Ebb)
        inv_Ebb = inv_mod(Ed[(0, 2)], Mod)
        C2 = [(Ed[(2, 0)] * inv_Ebb) % Mod, (2 * Ed[(1, 1)] * inv_Ebb) % Mod, nmod_poly([1], P)]

        def s_add(A, B, sign=1):
            return [((A[i] if i < len(A) else nmod_poly([0], P)) + sign * (B[i] if i < len(B) else nmod_poly([0], P))) % Mod for i in range(2)]

        def s_mul(A, B):
            # A, B length 2: (a0 + a1 s)(b0 + b1 s) mod (s^2 + c1 s + c0)
            a0, a1 = A[0], A[1]
            b0_s, b1_s = B[0], B[1]
            p0 = (a0 * b0_s) % Mod
            p1 = (a0 * b1_s + a1 * b0_s) % Mod
            p2 = (a1 * b1_s) % Mod
            return [(p0 - p2 * C2[0]) % Mod, (p1 - p2 * C2[1]) % Mod]

        def s_inv(A):
            # Inverse of a0 + a1 s mod (s^2 + c1 s + c0):
            # (a0 + a1 s)(a0 - a1 c1 - a1 s) = a0^2 - a0 a1 c1 + a1^2 c0!
            a0, a1 = A[0], A[1]
            norm = (a0 * a0 - a0 * a1 * C2[1] + a1 * a1 * C2[0]) % Mod
            inv_n = inv_mod(norm, Mod)
            return [((a0 - a1 * C2[1]) * inv_n) % Mod, ((-a1) * inv_n) % Mod]

        s_var = [nmod_poly([0], P), nmod_poly([1], P)]
        s2_var = s_mul(s_var, s_var)
        s3_var = s_mul(s2_var, s_var)
        s4_var = s_mul(s2_var, s2_var)
        inv2 = pow(2, -1, P)
        inv3 = pow(3, -1, P)
        inv6 = pow(6, -1, P)
        inv24 = pow(24, -1, P)

        # E(R+eps, b0 + s*eps + b2_half*eps^2 + b3_sixth*eps^3) == 0:
        # eps^3 coeff: 1/6(E_30 + 3 E_21 s + 3 E_12 s^2 + E_03 s^3) + (E_11 + E_02 s) * b2_half = 0
        E_11_s = [Ed[(1, 1)], Ed[(0, 2)]]
        inv_E11_s = s_inv(E_11_s)
        cub_E = [
            (inv6 * Ed[(3, 0)]) % Mod,
            (inv2 * Ed[(2, 1)]) % Mod,
        ]
        cub_E = s_add(cub_E, [inv2 * Ed[(1, 2)] * c % Mod for c in s2_var])
        cub_E = s_add(cub_E, [inv6 * Ed[(0, 3)] * c % Mod for c in s3_var])
        b2_half = s_mul([(-c) % Mod for c in cub_E], inv_E11_s)  # 1/2 b''(s)

        # Also eps^4 coeff of E to get b3_sixth = 1/6 b'''(s) so we get t2_half = 1/2 t''(s)!!
        # eps^4 of E: 1/24(E_40 + 4 E_31 s + 6 E_22 s^2 + 4 E_13 s^3 + E_04 s^4)
        #           + 1/2(E_21 + 2 E_12 s + E_03 s^2) * b2_half
        #           + 1/2 E_02 * b2_half^2 + (E_11 + E_02 s) * b3_sixth = 0
        quart_E = [(inv24 * Ed[(4, 0)]) % Mod, (inv6 * Ed[(3, 1)]) % Mod]
        quart_E = s_add(quart_E, [inv2 * inv2 * Ed[(2, 2)] * c % Mod for c in s2_var])
        quart_E = s_add(quart_E, [inv6 * Ed[(1, 3)] * c % Mod for c in s3_var])
        quart_E = s_add(quart_E, [inv24 * Ed[(0, 4)] * c % Mod for c in s4_var])
        quad_E_b = s_add([inv2 * Ed[(2, 1)] % Mod, Ed[(1, 2)] % Mod], [inv2 * Ed[(0, 3)] * c % Mod for c in s2_var])
        e4_tot = s_add(quart_E, s_mul(quad_E_b, b2_half))
        e4_tot = s_add(e4_tot, [inv2 * Ed[(0, 2)] * c % Mod for c in s_mul(b2_half, b2_half)])
        b3_sixth = s_mul([(-c) % Mod for c in e4_tot], inv_E11_s)

        # Expand Eb(eps) = eb1*eps + eb2*eps^2 + eb3*eps^3
        eb1 = E_11_s
        eb2 = s_add(quad_E_b, [Ed[(0, 2)] * c % Mod for c in b2_half])
        cub_Eb = [(inv6 * Ed[(3, 1)]) % Mod, (inv2 * Ed[(2, 2)]) % Mod]
        cub_Eb = s_add(cub_Eb, [inv2 * Ed[(1, 3)] * c % Mod for c in s2_var])
        cub_Eb = s_add(cub_Eb, [inv6 * Ed[(0, 4)] * c % Mod for c in s3_var])
        lin_Ebb = [Ed[(1, 2)], Ed[(0, 3)]]
        eb3 = s_add(cub_Eb, s_mul(lin_Ebb, b2_half))
        eb3 = s_add(eb3, [Ed[(0, 2)] * c % Mod for c in b3_sixth])

        # Expand Den(eps) = Dt(R+eps)*Eb(eps) = d1*eps + d2*eps^2 + d3*eps^3
        d1 = [dt0 * c % Mod for c in eb1]
        d2 = s_add([dt0 * c % Mod for c in eb2], [dt1 * c % Mod for c in eb1])
        d3 = s_add([dt0 * c % Mod for c in eb3], s_add([dt1 * c % Mod for c in eb2], [inv2 * dt2 * c % Mod for c in eb1]))

        # Expand Nt_red(eps) = n1*eps + n2*eps^2 + n3*eps^3
        n1 = [Nd[(1, 0)], Nd[(0, 1)]]
        quad_N = s_add([inv2 * Nd[(2, 0)] % Mod, Nd[(1, 1)] % Mod], [inv2 * Nd[(0, 2)] * c % Mod for c in s2_var])
        n2 = s_add(quad_N, [Nd[(0, 1)] * c % Mod for c in b2_half])
        cub_N = [(inv6 * Nd[(3, 0)]) % Mod, (inv2 * Nd[(2, 1)]) % Mod]
        cub_N = s_add(cub_N, [inv2 * Nd[(1, 2)] * c % Mod for c in s2_var])
        cub_N = s_add(cub_N, [inv6 * Nd[(0, 3)] * c % Mod for c in s3_var])
        n3 = s_add(cub_N, s_mul([Nd[(1, 1)], Nd[(0, 2)]], b2_half))
        n3 = s_add(n3, [Nd[(0, 1)] * c % Mod for c in b3_sixth])

        # Verify n1 == t0_m * d1!
        chk0 = s_add(n1, [t0_m * c % Mod for c in d1], sign=-1)
        assert chk0[0].is_zero() and chk0[1].is_zero(), "Order-0 t0 mismatch!"

        # t(eps) = t0 + t1*eps + t2_half*eps^2:
        # d1 * t1 + d2 * t0 = n2  =>  t1 = (n2 - t0*d2) * d1^{-1}
        inv_d1 = s_inv(d1)
        t1 = s_mul(s_add(n2, [t0_m * c % Mod for c in d2], sign=-1), inv_d1)
        # d1 * t2_half + d2 * t1 + d3 * t0 = n3
        rhs_t2 = s_add(n3, s_add(s_mul(d2, t1), [t0_m * c % Mod for c in d3]), sign=-1)
        t2_half = s_mul(rhs_t2, inv_d1)

        # Now expand R(eps) = R_m + eps, b(eps) = b0 + s*eps + b2_half*eps^2, t(eps) = t0_m + t1*eps + t2_half*eps^2
        # inside F(z) and F_*(z) = F(z)/(z - (R_m + eps)) up to eps^2!
        # Represent truncated series in eps of length 3: [c_0, c_1, c_2] where each c_i is [a_0, a_1] in B_s!
        z_s = [nmod_poly([0], P), nmod_poly([0], P)]
        one_s = [nmod_poly([1], P), nmod_poly([0], P)]
        def e_const(poly_R): return [[poly_R % Mod, nmod_poly([0], P)], z_s, z_s]
        def e_add(X, Y, sign=1): return [s_add(X[i], Y[i], sign=sign) for i in range(3)]
        def e_mul(X, Y):
            out = [z_s, z_s, z_s]
            for i in range(3):
                for j in range(3 - i):
                    out[i + j] = s_add(out[i + j], s_mul(X[i], Y[j]))
            return out

        R_e = [[R_m, nmod_poly([0], P)], one_s, z_s]
        b_e = [[b0, nmod_poly([0], P)], s_var, b2_half]
        t_e = [[t0_m, nmod_poly([0], P)], t1, t2_half]

        R2_e = e_mul(R_e, R_e)
        Pr_e = e_add(e_add(R2_e, e_mul(e_const(nmod_poly([6], P)), R_e)), e_const(nmod_poly([25], P)))
        Qr_e = e_add(e_add(R2_e, e_mul(e_const(nmod_poly([P - 6], P)), R_e)), e_const(nmod_poly([25], P)))
        Rm25_e = e_add(R_e, e_const(nmod_poly([P - 25], P)))
        Dd_e = e_mul(Rm25_e, e_mul(Pr_e, Qr_e))

        tA = e_mul(R_e, e_mul(Pr_e, Qr_e))
        tB = e_mul(e_mul(R_e, e_add(e_mul(e_const(nmod_poly([2], P)), R_e), e_const(nmod_poly([6], P)))), e_mul(Rm25_e, e_mul(Qr_e, b_e)))
        tC = e_mul(e_const(nmod_poly([12], P)), e_mul(R_e, e_mul(Rm25_e, e_mul(e_add(R2_e, e_const(nmod_poly([P - 25], P))), t_e))))
        half_e = e_add(e_add(tA, tB, sign=-1), tC, sign=-1)
        bmt_e = e_add(b_e, t_e, sign=-1)

        z_x = nmod_poly([0, 1], P)
        PZ = nmod_poly([25, 6, 1], P)
        QZ = nmod_poly([25, P - 6, 1], P)
        LZ_c = [int(x) for x in (PZ * QZ * nmod_poly([25, P - 1], P)).coeffs()]
        MZ_c = [int(x) for x in (z_x * PZ * QZ).coeffs()]
        TB_c = [int(x) for x in (z_x * nmod_poly([25, P - 1], P) * PZ.derivative() * QZ).coeffs()]
        TT_c = [int(x) for x in (z_x * nmod_poly([25, P - 1], P) * QZ.derivative() * PZ).coeffs()]

        F_z = []
        for k in range(6):
            clz = LZ_c[k] if k < len(LZ_c) else 0
            cmz = MZ_c[k] if k < len(MZ_c) else 0
            ctb = TB_c[k] if k < len(TB_c) else 0
            ctt = TT_c[k] if k < len(TT_c) else 0
            term = e_mul(e_const(nmod_poly([clz], P)), half_e)
            inner = e_add(e_mul(e_const(nmod_poly([ctb], P)), bmt_e), e_mul(e_const(nmod_poly([ctt], P)), t_e))
            inner = e_add(inner, e_const(nmod_poly([cmz], P)))
            term = e_add(term, e_mul(Dd_e, inner))
            F_z.append(term)

        # Synthetic division G_z = F_z / (z - R_e)!
        G_z = [None] * 5
        rem = F_z[5]
        G_z[4] = rem
        for k in range(4, 0, -1):
            rem = e_add(F_z[k], e_mul(rem, R_e))
            G_z[k - 1] = rem
        rem_end = e_add(F_z[0], e_mul(rem, R_e))
        for deg_e in range(3):
            assert rem_end[deg_e][0].is_zero() and rem_end[deg_e][1].is_zero(), f"G_z division failed at eps^{deg_e}"

        # G_z = [f0, f1, f2, f3, zeta]
        if mode == "z=0":
            # In z-coordinate: f0, f1 vanish at eps^0; f2, zeta invertible!
            f0, f1, f2, f3, zt = G_z
        else:
            # In z_tilde = 1/z coordinate: reverse coefficients [zeta, f3, f2, f1, f0]!
            f0, f1, f2, f3, zt = G_z[4], G_z[3], G_z[2], G_z[1], G_z[0]

        assert f0[0][0].is_zero() and f0[0][1].is_zero()
        assert f1[0][0].is_zero() and f1[0][1].is_zero()
        f2_0 = f2[0][0]
        f3_0 = f3[0][0]
        zt_0 = zt[0][0]
        assert f2_0.gcd(Mod).degree() == 0 and zt_0.gcd(Mod).degree() == 0
        disc_reg = (f3_0 * f3_0 - 4 * zt_0 * f2_0) % Mod
        assert disc_reg.gcd(Mod).degree() == 0, "Regular quadratic roots collided!"

        # Check non-pole condition for the regular quadratic q_reg(w) = zt_0 w^2 + f3_0 w + f2_0!
        # Note w = z for mode=="z=0" and w = 1/z for mode=="z=inf"; poles of z other than 0, inf are 25, R_m, and PQ!
        # Notice 25*z_tilde = 1 <=> w = 1/25; and PQ(1/w)*w^4 = PQ(w)/625 has same roots up to scaling!
        if mode == "z=0":
            q_25 = (zt_0 * 625 + f3_0 * 25 + f2_0) % Mod
            q_R = (zt_0 * R_m * R_m + f3_0 * R_m + f2_0) % Mod
        else:
            inv25 = pow(25, -1, P)
            q_25 = (zt_0 * inv25 * inv25 + f3_0 * inv25 + f2_0) % Mod
            invR = inv_mod(R_m, Mod)
            q_R = (zt_0 * invR * invR + f3_0 * invR + f2_0) % Mod
        assert q_25.gcd(Mod).degree() == 0 and q_R.gcd(Mod).degree() == 0

        # Now check f0[1] = a0 + a1*s (the eps^1 coefficient of f0 along C2(s) = 0)!
        # Must have a1 invertible mod Mod AND gcd_s(C2(s), a0 + a1*s) of degree 1?
        # Wait: a0 + a1*s has root s2 = -a0 / a1; s2 is a root of C2(s) iff C2(-a0/a1) == 0 mod Mod!
        a0, a1 = f0[1][0], f0[1][1]
        assert a1.gcd(Mod).degree() == 0, "a1 not invertible!"
        s2 = (-a0 * inv_mod(a1, Mod)) % Mod
        c2_at_s2 = (s2 * s2 + C2[1] * s2 + C2[0]) % Mod
        assert c2_at_s2.is_zero(), "s2 = -a0/a1 is NOT a root of C2(s)!"
        # The OTHER root s1 = -C2[1] - s2 must have s1 != s2, hence f0[1](s1) = a1*(s1 - s2) invertible mod Mod!
        s1 = (-C2[1] - s2) % Mod
        assert ((s1 - s2) % Mod).gcd(Mod).degree() == 0, "s1 == s2!"

        # Now evaluate on branch s2:
        #   f1_1_s2 = coeff of eps^1 in f1 at s = s2
        #   f0_2_s2 = coeff of eps^2 in f0 at s = s2 (must be invertible mod Mod!)
        f1_1_s2 = (f1[1][0] + f1[1][1] * s2) % Mod
        f0_2_s2 = (f0[2][0] + f0[2][1] * s2) % Mod
        assert f0_2_s2.gcd(Mod).degree() == 0, "f0_2_s2 not invertible!"

        # Check EXACT Lemma S4.5(i) ratio: (f1_1_s2)^2 == 24 * f0_2_s2 * f2_0  mod Mod!!
        # Wait: remember f0(eps) = f0[0] + f0[1]*eps + f0[2]*eps^2 where our e_mul accumulated Taylor coeffs directly,
        # so f0[2] IS ALREADY (1/2 d^2/d_eps^2 f0)!! Let's check: in b_e = [b0, s, b2_half], yes, index 2 IS the eps^2 coefficient!
        # And as xi1, xi2 ~ O(eps): G_z(z) = (z - xi1)(z - xi2)(zt_0 z^2 + f3_0 z + f2_0) + ...
        # => f0(eps) = xi1 * xi2 * f2_0 + O(eps^3),  f1(eps) = -(xi1 + xi2) * f2_0 + O(eps^2)!
        # => (xi1 + xi2)^2 / (xi1 * xi2) = (f1_1_s2 / (-f2_0))^2 / (f0_2_s2 / f2_0) = f1_1_s2^2 / (f0_2_s2 * f2_0) == 24!!
        diff_24 = (f1_1_s2 * f1_1_s2 - 24 * f0_2_s2 * f2_0) % Mod
        assert diff_24.is_zero(), f"Ratio != 24 on {mode}: diff={diff_24}"
        print(f"  [{mode}] ALL {Mod.degree()} nodes CERTIFIED: branch s1 has ord_eps(f0)=1 (theta_0 = 0), branch s2 has ord_eps(f0)=2 & (xi1+xi2)^2/(xi1*xi2) == 24 IDENTICALLY mod {mode}!", flush=True)

    analyze_factor(g1, "z=0")
    analyze_factor(g2, "z=inf")
    print(f"\nALL 58/58 EXCEPTIONAL NODES OF M2_aff 100% CERTIFIED (delta_Q(Y_0) = 0)! Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
