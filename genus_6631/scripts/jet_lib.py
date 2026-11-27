"""Pure helper library for evaluating exact companion jet moments from (Fz, Gz, kR_scale) over RXL/(s^W_LEN)."""
import sys
from pathlib import Path
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)
from ref_common import P
from ref_puiseux import ordx
from flint import nmod_poly

_zx = nmod_poly([0, 1], P)
_PZ = nmod_poly([25, 6, 1], P); _QZ = nmod_poly([25, P - 6, 1], P)
_LZ = _PZ * _QZ * nmod_poly([25, P - 1], P); _MZ = _zx * _PZ * _QZ
_VV = _zx * _LZ; _VV1 = _VV.derivative(); _VV2 = _VV1.derivative()
_TB = _zx * nmod_poly([25, P - 1], P) * _PZ.derivative() * _QZ
_TT = _zx * nmod_poly([25, P - 1], P) * _QZ.derivative() * _PZ
_AQ = (-3 * (3 * _LZ * _LZ - 4 * _LZ * _MZ + 8 * _MZ * _MZ))
_BL = (6 * (-_LZ + 2 * _MZ))

LZ_c = [int(x) for x in _LZ.coeffs()]; MZ_c = [int(x) for x in _MZ.coeffs()]
TB_c = [int(x) for x in _TB.coeffs()]; TT_c = [int(x) for x in _TT.coeffs()]
VV_c = [int(x) for x in _VV.coeffs()]; VV1_c = [int(x) for x in _VV1.coeffs()]; VV2_c = [int(x) for x in _VV2.coeffs()]
AQ_c = [int(x) for x in _AQ.coeffs()]; BL_c = [int(x) for x in _BL.coeffs()]

def inv_series(RXL, KL, u_poly, n_len):
    cs = u_poly.coeffs()
    inv0 = KL(1) / cs[0]
    out = [inv0] + [KL(0)] * (n_len - 1)
    for mk in range(1, n_len):
        acc = KL(0)
        for ik in range(1, min(mk + 1, len(cs))):
            acc = acc + cs[ik] * out[mk - ik]
        out[mk] = -inv0 * acc
    return RXL(out)

def eval_jet_moments_from_Fz_Gz(RXL, KL, Fz, Gz, kR_scale, W_LEN):
    cm = RXL([KL(0)] * W_LEN + [KL(1)])
    f0, f1, f2, f3, zt = Gz
    zbK = KL(0)
    for zb_cand in (0, 1, 2, 3, 4, 6, 7, 11, 13, 17, 19):
        val_zb = (f0 + KL(zb_cand)*f1 + KL(zb_cand**2)*f2 + KL(zb_cand**3)*f3 + KL(zb_cand**4)*zt)
        if not val_zb.is_zero() and not val_zb[0].is_zero():
            zbK = KL(zb_cand); break
    if ordx(zt) == 0:
        inv_zt = inv_series(RXL, KL, zt, W_LEN)
        gm_c = [(Gz[i] * inv_zt) % cm for i in range(4)]
        use_recip = False
    else:
        Gz_sh = list(Gz)
        for st in range(4):
            for kt in range(3, st - 1, -1): Gz_sh[kt] = (Gz_sh[kt] + zbK * Gz_sh[kt + 1]) % cm
        inv_h0 = inv_series(RXL, KL, Gz_sh[0], W_LEN)
        gm_c = [(Gz_sh[4 - i] * inv_h0) % cm for i in range(4)]
        use_recip = True
    def p_mul(A, B):
        out = [RXL([]) for _ in range(len(A) + len(B) - 1)]
        for ia, ca in enumerate(A):
            if not ca.is_zero():
                for ib, cb in enumerate(B):
                    if not cb.is_zero(): out[ia + ib] = (out[ia + ib] + ca * cb) % cm
        return out
    def p_lin(A, cA, B, cB):
        m = max(len(A), len(B))
        return [((A[i] if i < len(A) else RXL([]))*KL(cA%P) + (B[i] if i < len(B) else RXL([]))*KL(cB%P)) % cm for i in range(m)]
    F1z = [Fz[i]*KL(i) for i in range(1, 6)]
    F2z = [Fz[i]*KL(i*(i-1)) for i in range(2, 6)]
    F3z = [Fz[i]*KL(i*(i-1)*(i-2)) for i in range(3, 6)]
    VVz = [RXL([KL(c)]) for c in VV_c]; VV1z = [RXL([KL(c)]) for c in VV1_c]; VV2z = [RXL([KL(c)]) for c in VV2_c]
    AQz = [RXL([KL(c)]) for c in AQ_c]; BLz = [RXL([KL(c)]) for c in BL_c]
    Jz = p_lin(p_mul(VVz, F2z), 1, p_mul(VV1z, F1z), -2)
    Kpz = p_lin(p_lin(p_mul(p_mul(VVz, VVz), F3z), 1, p_mul(p_mul(VVz, VV1z), F2z), -3), 1,
                p_mul(p_lin(p_mul(VV1z, VV1z), 2, p_mul(VVz, VV2z), -1), F1z), 3)
    F1_sq = p_mul(F1z, F1z)
    Nz = [(c * kR_scale) % cm for c in p_lin(p_lin(p_mul(AQz, F1_sq), 1, p_mul(p_mul(BLz, Jz), F1z), 1), 1,
                                             p_lin(p_mul(Kpz, F1z), 3, p_mul(Jz, Jz), -5), 1)]
    Dz = [(c * KL(24)) % cm for c in p_mul(VVz, p_mul(F1_sq, F1z))]
    if not use_recip:
        def rem4(Pz):
            rp = list(Pz) + [RXL([])] * max(0, 4 - len(Pz))
            for dc in range(len(rp) - 1, 3, -1):
                lc = rp[dc]
                if not lc.is_zero():
                    for j in range(4): rp[dc - 4 + j] = (rp[dc - 4 + j] - lc * gm_c[j]) % cm
            return rp[:4]
        Nr, Dr = rem4(Nz), rem4(Dz)
    else:
        def sh_rev4(Pz):
            sh = list(Pz) + [RXL([])] * (19 - len(Pz))
            for st in range(18):
                for kt in range(17, st - 1, -1): sh[kt] = (sh[kt] + zbK * sh[kt + 1]) % cm
            rev = sh[::-1]
            for dc in range(18, 3, -1):
                lc = rev[dc]
                if not lc.is_zero():
                    for j in range(4): rev[dc - 4 + j] = (rev[dc - 4 + j] - lc * gm_c[j]) % cm
            return rev[:4]
        Nr, Dr = sh_rev4(Nz), sh_rev4(Dz)
    def poly_of_MG(Pr4):
        cols = []; cur = list(Pr4)
        for _ in range(4):
            cols.append(list(cur)); c3 = cur[3]
            cur = [(-c3 * gm_c[0]) % cm, (cur[0] - c3 * gm_c[1]) % cm, (cur[1] - c3 * gm_c[2]) % cm, (cur[2] - c3 * gm_c[3]) % cm]
        return [[cols[col][row] for col in range(4)] for row in range(4)]
    M_N, M_D = poly_of_MG(Nr), poly_of_MG(Dr)
    M_var = poly_of_MG([RXL([]), RXL([KL(1)]), RXL([]), RXL([])])
    pairs = [(0,1,2,3,+1), (0,2,1,3,-1), (0,3,1,2,+1), (1,2,0,3,+1), (1,3,0,2,-1), (2,3,0,1,+1)]
    detD = RXL([])
    for c0, c1, c2, c3, sgn in pairs:
        term = (((M_D[0][c0]*M_D[1][c1] - M_D[0][c1]*M_D[1][c0]) % cm) * ((M_D[2][c2]*M_D[3][c3] - M_D[2][c3]*M_D[3][c2]) % cm)) % cm
        detD = (detD + term * KL(1 if sgn > 0 else P - 1)) % cm
    def det3(M3):
        return (M3[0][0]*((M3[1][1]*M3[2][2] - M3[1][2]*M3[2][1]) % cm)
              - M3[0][1]*((M3[1][0]*M3[2][2] - M3[1][2]*M3[2][0]) % cm)
              + M3[0][2]*((M3[1][0]*M3[2][1] - M3[1][1]*M3[2][0]) % cm)) % cm
    AdjD = [[None]*4 for _ in range(4)]
    for j_r in range(4):
        rr = [r for r in range(4) if r != j_r]
        for i_c in range(4):
            cr = [c for c in range(4) if c != i_c]
            d_sub = det3([[M_D[r][c] for c in cr] for r in rr])
            AdjD[i_c][j_r] = (-d_sub) % cm if ((i_c + j_r) & 1) else d_sub
    def mat_mul4(X, Y):
        return [[sum(((X[r][k]*Y[k][c])%cm for k in range(4)), RXL([])) % cm for c in range(4)] for r in range(4)]
    def mat_tr4(X):
        return (X[0][0] + X[1][1] + X[2][2] + X[3][3]) % cm
    A_jh = mat_mul4(AdjD, M_N)
    tr0 = mat_tr4(A_jh); tr1 = mat_tr4(mat_mul4(M_var, A_jh)); trA2 = mat_tr4(mat_mul4(A_jh, A_jh))
    return {"tr0": (tr0 * KL((P+1)//2)) % cm, "tr1": (tr1 * KL((P+1)//2)) % cm,
            "num_piH": ((tr0*tr0 - trA2*KL(2)) * KL(pow(8,-1,P))) % cm, "detD": detD, "detD2": (detD * detD) % cm}

def rich_fin_cands(RXL, KL, Rs, bs, tj, sj, cm, is_P=False, wPj=None, tauPj=None):
    R2 = (Rs*Rs)%cm; Pr = (R2+KL(6)*Rs+RXL([KL(25)]))%cm; Qr = (R2-KL(6)*Rs+RXL([KL(25)]))%cm
    Rm25 = (Rs-RXL([KL(25)]))%cm
    if not is_P:
        Dd = (((Rm25*Pr)%cm)*Qr)%cm
        half = (((Rs*Pr)%cm)*Qr - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*bs - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*tj)%cm)))%cm
        bmt = (bs - tj)%cm; tau_u = sj
    else:
        Rm3 = (Rs-RXL([KL(3)]))%cm; Dd = (Rm25*Qr)%cm
        half = ((Rs*Qr) - (((KL(2)*Rs*Rm3)%cm)*Rm25)%cm*tj - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*wPj)%cm
        bmt = (Pr*wPj)%cm; tau_u = tauPj
    Fz = [(KL(LZ_c[kf] if kf<len(LZ_c) else 0)*half + ((Dd*((KL(TB_c[kf] if kf<len(TB_c) else 0)*bmt + KL(TT_c[kf] if kf<len(TT_c) else 0)*tj + KL(MZ_c[kf] if kf<len(MZ_c) else 0))%cm))%cm))%cm for kf in range(6)]
    Gz = [None]*5; rg = Fz[5]; Gz[4] = rg
    for kf in range(4, 0, -1): rg = (Fz[kf]+((rg*Rs)%cm))%cm; Gz[kf-1] = rg
    jm = eval_jet_moments_from_Fz_Gz(RXL, KL, Fz, Gz, Dd, cm.degree())
    f0, f1, f2, f3, zt = Gz; tr0 = jm["tr0"]; tr1 = jm["tr1"]; piH = jm["num_piH"]; dD = jm["detD"]; dD2 = jm["detD2"]
    gR0 = (f0 + ((f1 + ((f2 + ((f3 + ((zt*Rs)%cm))%cm)*Rs)%cm)*Rs)%cm)*Rs)%cm
    gR1 = (f1 + ((KL(2)*f2 + ((KL(3)*f3 + ((KL(4)*zt*Rs)%cm))%cm)*Rs)%cm)*Rs)%cm
    g25_0 = (f0 + KL(25)*f1 + KL(625)*f2 + KL(15625)*f3 + KL(390625)*zt)%cm
    II = (KL(12)*zt*f0 - KL(3)*f3*f1 + f2*f2)%cm
    JJ = (KL(72)*zt*f2*f0 + KL(9)*f3*f2*f1 - KL(27)*zt*f1*f1 - KL(27)*f3*f3*f0 - KL(2)*f2*f2*f2)%cm
    discG = (KL(4)*II*II*II - JJ*JJ)%cm
    Ffer = (KL(3)*tau_u*tau_u - KL(2)*f2*tau_u + f1*f3 - KL(4)*zt*f0)%cm
    tbary = (KL(3)*tau_u - f2)%cm
    tauR = (tau_u + ((f3*Rs)%cm) + ((KL(2)*zt*R2)%cm))%cm
    gR2 = (f2 + ((KL(3)*f3 + ((KL(6)*zt*Rs)%cm))%cm)*Rs)%cm
    num_thR = (tauR*tauR - gR2*tauR + ((f3+KL(4)*zt*Rs)%cm)*gR1)%cm
    cands = [
        ("H1+H2", tr0, dD), ("H1*H2", piH, dD2),
        ("f0*(H1+H2)", (f0*tr0)%cm, dD), ("f0^2*H1H2", (((f0*f0)%cm)*piH)%cm, dD2),
        ("zt*(H1+H2)", (zt*tr0)%cm, dD), ("zt^2*H1H2", (((zt*zt)%cm)*piH)%cm, dD2),
        ("gR0*(H1+H2)", (gR0*tr0)%cm, dD), ("gR0^2*(H1+H2)", (((gR0*gR0)%cm)*tr0)%cm, dD),
        ("gR0^3*(H1+H2)", (((((gR0*gR0)%cm)*gR0)%cm)*tr0)%cm, dD),
        ("gR0^2*H1H2", (((gR0*gR0)%cm)*piH)%cm, dD2), ("gR0^4*H1H2", (((((gR0*gR0)%cm)*(gR0*gR0)%cm)%cm)*piH)%cm, dD2),
        ("gR0^6*H1H2", (((((((gR0*gR0)%cm)*gR0)%cm)**2)%cm)*piH)%cm, dD2),
        ("discG*(H1+H2)", (discG*tr0)%cm, dD), ("discG^2*H1H2", (((discG*discG)%cm)*piH)%cm, dD2),
        ("vartheta_R", num_thR, (zt*gR0)%cm),
        ("Ffer/gR0", Ffer, gR0), ("Ffer/f0", Ffer, f0), ("Ffer/zt", Ffer, zt), ("Ffer/g25_0", Ffer, g25_0),
        ("Ffer/I", Ffer, II), ("Ffer^2/discG", (Ffer*Ffer)%cm, discG), ("discG/Ffer^2", discG, (Ffer*Ffer)%cm),
        ("I^3/discG", (((II*II)%cm)*II)%cm, discG), ("discG/I^3", discG, (((II*II)%cm)*II)%cm),
        ("tbary^2/I", (tbary*tbary)%cm, II), ("tbary*gR0/I", (tbary*gR0)%cm, II),
    ]
    for rn, rho in [("bmt", bmt), ("t", tj)]:
        rho2 = (rho*rho)%cm
        psi_num = (KL(144)*(rho2*piH)%cm - KL(12)*(((rho*tr0)%cm)*dD)%cm + dD2)%cm
        s1_num = (KL(12)*((rho*tr0)%cm) - dD)%cm
        s2_num = (KL(12)*((rho*tr0)%cm) - KL(2)*dD)%cm
        cands.extend([
            (f"{rn}*(H1+H2)", (rho*tr0)%cm, dD), (f"{rn}*tr1", (rho*tr1)%cm, dD),
            (f"{rn}*H1H2", (rho*piH)%cm, dD2), (f"{rn}^2*H1H2", (rho2*piH)%cm, dD2),
            (f"sub1_{rn}", s1_num, (rho*dD)%cm), (f"sub2_{rn}", s2_num, (rho*dD)%cm),
            (f"Psi0_{rn}", psi_num, dD2), (f"Psi1_{rn}", psi_num, (rho*dD2)%cm), (f"Psi2_{rn}", psi_num, (rho2*dD2)%cm),
            (f"{rn}/discG", rho, discG), (f"discG/{rn}", discG, rho),
            (f"{rn}^2/discG", rho2, discG), (f"discG/{rn}^2", discG, rho2),
            (f"Ffer/{rn}", Ffer, rho), (f"Ffer^2/{rn}", (Ffer*Ffer)%cm, rho), (f"{rn}/Ffer^2", rho, (Ffer*Ffer)%cm),
            (f"{rn}/gR0^2", rho, (gR0*gR0)%cm), (f"gR0^2/{rn}", (gR0*gR0)%cm, rho),
            (f"{rn}/gR0^3", rho, (((gR0*gR0)%cm)*gR0)%cm), (f"gR0^3/{rn}", (((gR0*gR0)%cm)*gR0)%cm, rho),
        ])
    if is_P:
        Rc = (-RXL([KL(6)]) - Rs)%cm
        gRc0 = (f0 + ((f1 + ((f2 + ((f3 + ((zt*Rc)%cm))%cm)*Rc)%cm)*Rc)%cm)*Rc)%cm
        tbmt = (tj * bmt)%cm
        cands.extend([
            ("gRc0*(H1+H2)", (gRc0*tr0)%cm, dD), ("gRc0^2*H1H2", (((gRc0*gRc0)%cm)*piH)%cm, dD2),
            ("Ffer/gRc0", Ffer, gRc0), ("gRc0/bmt", gRc0, bmt), ("bmt/gRc0", bmt, gRc0),
            ("t/bmt", tj, bmt), ("bmt/t", bmt, tj),
            ("t*bmt*(H1+H2)", (tbmt*tr0)%cm, dD), ("t*bmt*H1H2", (tbmt*piH)%cm, dD2),
            ("sub_t1_bmt1", (KL(12)*((tbmt*tr0)%cm) - ((tj+bmt)%cm*dD)%cm)%cm, (tbmt*dD)%cm),
            ("sub_t2_bmt0", (KL(12)*((tbmt*tr0)%cm) - KL(2)*((bmt*dD)%cm))%cm, (tbmt*dD)%cm),
            ("gR0^3/discG", (((gR0*gR0)%cm)*gR0)%cm, discG), ("discG/gR0^3", discG, (((gR0*gR0)%cm)*gR0)%cm),
            ("gR0^2*gRc0*(H1+H2)", ((((gR0*gR0)%cm)*gRc0)%cm*tr0)%cm, dD),
            ("gR0^3*gRc0*(H1+H2)", (((((gR0*gR0)%cm)*gR0)%cm)*gRc0)%cm*tr0%cm, dD),
            ("gR0^4*gRc0^2*H1H2", ((((((gR0*gR0)%cm)*(gR0*gR0)%cm)%cm)*((gRc0*gRc0)%cm))%cm*piH)%cm, dD2),
        ])
    return cands, ordx(dD2)

def eval_full_companion_data(RXL, KL, Fz, Gz, kR_scale, W_LEN, fixed_zb=None):
    """Evaluate FULL companion operators M_var (z or w=1/(z-zb)), M_Pz, M_Qz, and A_jh = Adj(M_D)*M_N!
    IMPORTANT: use a FIXED z_base across all branches of a center (passed as fixed_zb) so that every candidate
    corresponds to the EXACT SAME rational function in Q(C) on all branches!"""
    cm = RXL([KL(0)] * W_LEN + [KL(1)])
    f0, f1, f2, f3, zt = Gz
    if fixed_zb is None and ordx(zt) != 0:
        fixed_zb = 7
    if fixed_zb is None:
        use_recip = False; zbK = KL(0)
        inv_zt = inv_series(RXL, KL, zt, W_LEN)
        gm_c = [(Gz[i] * inv_zt) % cm for i in range(4)]
    else:
        use_recip = True; zbK = KL(fixed_zb)
        Gz_sh = list(Gz)
        for st in range(4):
            for kt in range(3, st - 1, -1): Gz_sh[kt] = (Gz_sh[kt] + zbK * Gz_sh[kt + 1]) % cm
        inv_h0 = inv_series(RXL, KL, Gz_sh[0], W_LEN)
        gm_c = [(Gz_sh[4 - i] * inv_h0) % cm for i in range(4)]

    def p_mul(A, B):
        out = [RXL([]) for _ in range(len(A) + len(B) - 1)]
        for ia, ca in enumerate(A):
            if not ca.is_zero():
                for ib, cb in enumerate(B):
                    if not cb.is_zero(): out[ia + ib] = (out[ia + ib] + ca * cb) % cm
        return out
    def p_lin(A, cA, B, cB):
        m = max(len(A), len(B))
        return [((A[i] if i < len(A) else RXL([]))*KL(cA%P) + (B[i] if i < len(B) else RXL([]))*KL(cB%P)) % cm for i in range(m)]

    F1z = [Fz[i]*KL(i) for i in range(1, 6)]
    F2z = [Fz[i]*KL(i*(i-1)) for i in range(2, 6)]
    F3z = [Fz[i]*KL(i*(i-1)*(i-2)) for i in range(3, 6)]
    VVz = [RXL([KL(c)]) for c in VV_c]; VV1z = [RXL([KL(c)]) for c in VV1_c]; VV2z = [RXL([KL(c)]) for c in VV2_c]
    AQz = [RXL([KL(c)]) for c in AQ_c]; BLz = [RXL([KL(c)]) for c in BL_c]
    Jz = p_lin(p_mul(VVz, F2z), 1, p_mul(VV1z, F1z), -2)
    Kpz = p_lin(p_lin(p_mul(p_mul(VVz, VVz), F3z), 1, p_mul(p_mul(VVz, VV1z), F2z), -3), 1,
                p_mul(p_lin(p_mul(VV1z, VV1z), 2, p_mul(VVz, VV2z), -1), F1z), 3)
    F1_sq = p_mul(F1z, F1z)
    Nz = [(c * kR_scale) % cm for c in p_lin(p_lin(p_mul(AQz, F1_sq), 1, p_mul(p_mul(BLz, Jz), F1z), 1), 1,
                                             p_lin(p_mul(Kpz, F1z), 3, p_mul(Jz, Jz), -5), 1)]
    Dz = [(c * KL(24)) % cm for c in p_mul(VVz, p_mul(F1_sq, F1z))]

    if not use_recip:
        def rem4(Pz):
            rp = list(Pz) + [RXL([])] * max(0, 4 - len(Pz))
            for dc in range(len(rp) - 1, 3, -1):
                lc = rp[dc]
                if not lc.is_zero():
                    for j in range(4): rp[dc - 4 + j] = (rp[dc - 4 + j] - lc * gm_c[j]) % cm
            return rp[:4]
        Nr, Dr = rem4(Nz), rem4(Dz)
    else:
        def sh_rev(Pz, deg_d):
            sh = list(Pz) + [RXL([])] * (deg_d + 1 - len(Pz))
            for st in range(deg_d):
                for kt in range(deg_d - 1, st - 1, -1): sh[kt] = (sh[kt] + zbK * sh[kt + 1]) % cm
            rev = sh[::-1]
            for dc in range(deg_d, 3, -1):
                lc = rev[dc]
                if not lc.is_zero():
                    for j in range(4): rev[dc - 4 + j] = (rev[dc - 4 + j] - lc * gm_c[j]) % cm
            return rev[:4]
        Nr, Dr = sh_rev(Nz, 18), sh_rev(Dz, 18)

    def poly_of_MG(Pr4):
        cols = []; cur = list(Pr4)
        for _ in range(4):
            cols.append(list(cur)); c3 = cur[3]
            cur = [(-c3 * gm_c[0]) % cm, (cur[0] - c3 * gm_c[1]) % cm, (cur[1] - c3 * gm_c[2]) % cm, (cur[2] - c3 * gm_c[3]) % cm]
        return [[cols[col][row] for col in range(4)] for row in range(4)]
    def mat_mul4(X, Y):
        return [[sum(((X[r][k]*Y[k][c])%cm for k in range(4)), RXL([])) % cm for c in range(4)] for r in range(4)]
    def mat_tr4(X):
        return (X[0][0] + X[1][1] + X[2][2] + X[3][3]) % cm

    M_N, M_D = poly_of_MG(Nr), poly_of_MG(Dr)
    M_var = poly_of_MG([RXL([]), RXL([KL(1)]), RXL([]), RXL([])])
    M_v2 = mat_mul4(M_var, M_var); M_v3 = mat_mul4(M_v2, M_var)

    pairs = [(0,1,2,3,+1), (0,2,1,3,-1), (0,3,1,2,+1), (1,2,0,3,+1), (1,3,0,2,-1), (2,3,0,1,+1)]
    detD = RXL([])
    for c0, c1, c2, c3, sgn in pairs:
        term = (((M_D[0][c0]*M_D[1][c1] - M_D[0][c1]*M_D[1][c0]) % cm) * ((M_D[2][c2]*M_D[3][c3] - M_D[2][c3]*M_D[3][c2]) % cm)) % cm
        detD = (detD + term * KL(1 if sgn > 0 else P - 1)) % cm
    def det3(M3):
        return (M3[0][0]*((M3[1][1]*M3[2][2] - M3[1][2]*M3[2][1]) % cm)
              - M3[0][1]*((M3[1][0]*M3[2][2] - M3[1][2]*M3[2][0]) % cm)
              + M3[0][2]*((M3[1][0]*M3[2][1] - M3[1][1]*M3[2][0]) % cm)) % cm
    AdjD = [[None]*4 for _ in range(4)]
    for j_r in range(4):
        rr = [r for r in range(4) if r != j_r]
        for i_c in range(4):
            cr = [c for c in range(4) if c != i_c]
            d_sub = det3([[M_D[r][c] for c in cr] for r in rr])
            AdjD[i_c][j_r] = (-d_sub) % cm if ((i_c + j_r) & 1) else d_sub

    A_jh = mat_mul4(AdjD, M_N)   # = detD * h(z_i) on eigenbasis!
    trA_k = [mat_tr4(A_jh), mat_tr4(mat_mul4(M_var, A_jh)), mat_tr4(mat_mul4(M_v2, A_jh)), mat_tr4(mat_mul4(M_v3, A_jh))]
    pk_v = [RXL([KL(4)]), mat_tr4(M_var), mat_tr4(M_v2), mat_tr4(M_v3)]
    trA2 = mat_tr4(mat_mul4(A_jh, A_jh))

    # Also if not use_recip, build M_Pz^2 * A_jh and M_Qz^2 * A_jh for P(z)^2 h(z) and Q(z)^2 h(z)!
    tr_P2A, tr_Q2A = [], []
    if not use_recip:
        M_Pz = poly_of_MG([RXL([KL(25)]), RXL([KL(6)]), RXL([KL(1)]), RXL([])])
        M_Qz = poly_of_MG([RXL([KL(25)]), RXL([KL(P - 6)]), RXL([KL(1)]), RXL([])])
        M_P2A = mat_mul4(mat_mul4(M_Pz, M_Pz), A_jh)
        M_Q2A = mat_mul4(mat_mul4(M_Qz, M_Qz), A_jh)
        for M_vk in [None, M_var, M_v2, M_v3]:
            tr_P2A.append(mat_tr4(M_P2A if M_vk is None else mat_mul4(M_vk, M_P2A)))
            tr_Q2A.append(mat_tr4(M_Q2A if M_vk is None else mat_mul4(M_vk, M_Q2A)))

    return {
        "tr0": (trA_k[0] * KL((P+1)//2)) % cm,  # detD * (H1 + H2)
        "trA_k": trA_k,                         # detD * sum_{i=1}^4 var_i^k h(z_i), k=0..3
        "pk_v": pk_v,                           # sum_{i=1}^4 var_i^k, k=0..3
        "tr_P2A": tr_P2A,                       # detD * sum z_i^k P(z_i)^2 h(z_i), k=0..3
        "tr_Q2A": tr_Q2A,                       # detD * sum z_i^k Q(z_i)^2 h(z_i), k=0..3
        "num_piH": ((trA_k[0]*trA_k[0] - trA2*KL(2)) * KL(pow(8,-1,P))) % cm,
        "detD": detD, "detD2": (detD * detD) % cm,
    }

def build_super_cands(RXL, KL, Rs, bs, tj, sj, cm, fixed_zb=None, is_P=False, wPj=None, tauPj=None, is_inf=False, ys=None):
    R2 = (Rs*Rs)%cm; Pr = (R2+KL(6)*Rs+RXL([KL(25)]))%cm; Qr = (R2-KL(6)*Rs+RXL([KL(25)]))%cm; Rm25 = (Rs-RXL([KL(25)]))%cm
    if not is_inf:
        if not is_P:
            Dd = (((Rm25*Pr)%cm)*Qr)%cm
            half = (((Rs*Pr)%cm)*Qr - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*bs - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*tj)%cm)))%cm
            bmt = (bs - tj)%cm; tau_u = sj; uy = RXL([KL(1)])
        else:
            Rm3 = (Rs-RXL([KL(3)]))%cm; Dd = (Rm25*Qr)%cm
            half = ((Rs*Qr) - (((KL(2)*Rs*Rm3)%cm)*Rm25)%cm*tj - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*wPj)%cm
            bmt = (Pr*wPj)%cm; tau_u = tauPj; uy = RXL([KL(1)])
    else:
        if not is_P:
            Dd = (((Rm25*Pr)%cm)*Qr)%cm
            half = ((((Rs*Pr)%cm)*Qr)%cm*ys - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*tj)%cm)))%cm
            bmt = (RXL([KL(1)]) - tj)%cm; tau_u = sj; uy = ys
        else:
            Rm3 = (Rs-RXL([KL(3)]))%cm; Dd = (Rm25*Qr)%cm
            half = (((Rs*Qr)%cm)*ys - (((KL(2)*Rs*Rm3)%cm)*Rm25)%cm*tj - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*wPj)%cm
            bmt = (Pr*wPj)%cm; tau_u = tauPj; uy = ys

    Fz = [(KL(LZ_c[kf] if kf<len(LZ_c) else 0)*half + ((Dd*((KL(TB_c[kf] if kf<len(TB_c) else 0)*bmt + KL(TT_c[kf] if kf<len(TT_c) else 0)*tj + KL(MZ_c[kf] if kf<len(MZ_c) else 0)*uy)%cm))%cm))%cm for kf in range(6)]
    Gz = [None]*5; rg = Fz[5]; Gz[4] = rg
    for kf in range(4, 0, -1): rg = (Fz[kf]+((rg*Rs)%cm))%cm; Gz[kf-1] = rg
    jm = eval_full_companion_data(RXL, KL, Fz, Gz, Dd, cm.degree(), fixed_zb=fixed_zb)
    f0, f1, f2, f3, zt = Gz; tr0 = jm["tr0"]; piH = jm["num_piH"]; dD = jm["detD"]; dD2 = jm["detD2"]

    gR0 = (f0 + ((f1 + ((f2 + ((f3 + ((zt*Rs)%cm))%cm)*Rs)%cm)*Rs)%cm)*Rs)%cm
    gR1 = (f1 + ((KL(2)*f2 + ((KL(3)*f3 + ((KL(4)*zt*Rs)%cm))%cm)*Rs)%cm)*Rs)%cm
    gR2 = (f2 + ((KL(3)*f3 + ((KL(6)*zt*Rs)%cm))%cm)*Rs)%cm
    g25_0 = (f0 + KL(25)*f1 + KL(625)*f2 + KL(15625)*f3 + KL(390625)*zt)%cm
    II = (KL(12)*zt*f0 - KL(3)*f3*f1 + f2*f2)%cm
    JJ = (KL(72)*zt*f2*f0 + KL(9)*f3*f2*f1 - KL(27)*zt*f1*f1 - KL(27)*f3*f3*f0 - KL(2)*f2*f2*f2)%cm
    discG = (KL(4)*II*II*II - JJ*JJ)%cm
    Ffer = (KL(3)*tau_u*tau_u - KL(2)*f2*tau_u + f1*f3 - KL(4)*zt*f0)%cm
    tbary = (KL(3)*tau_u - f2)%cm
    tauR = (tau_u + ((f3*Rs)%cm) + ((KL(2)*zt*R2)%cm))%cm
    num_thR = (tauR*tauR - gR2*tauR + ((f3+KL(4)*zt*Rs)%cm)*gR1)%cm

    # Also remainder of Gz(z) = zt*P(z)^2 + (a3_P*z + a2_P)*P(z) + ... -> tau_P_rem = tau_u - (50*zt + a2_P)!
    # Divide Gz by P(z) = z^2 + 6z + 25:
    # Gz = (zt*z^2 + (f3 - 6*zt)*z + (f2 - 6*f3 + 11*zt))*P(z) + ...
    # Divide quotient by P(z): zt*P(z) + (f3 - 12*zt)*z + (f2 - 6*f3 - 14*zt), so a2_P = f2 - 6*f3 - 14*zt!
    # Check at P(z)^2 = z^4 + 12z^3 + 86z^2 + 300z + 625: f3=12, f2=86 => a2_P = 86 - 72 - 14 = 0!
    # And at P(z)^2, tau_u = 2*25*zt = 50*zt? Wait: if {p+, p-} matched with {p+, p-}, p+*p- + p+*p- = 50*zt!
    a2_P = (f2 - KL(6)*f3 - KL(14)*zt)%cm
    a2_Q = (f2 + KL(6)*f3 - KL(14)*zt)%cm
    tau_Prem = (tau_u - KL(50)*zt - a2_P)%cm
    tau_Qrem = (tau_u - KL(50)*zt - a2_Q)%cm

    cands = [
        ("H1+H2", tr0, dD), ("H1*H2", piH, dD2),
        ("f0*(H1+H2)", (f0*tr0)%cm, dD), ("f0^2*H1H2", (((f0*f0)%cm)*piH)%cm, dD2),
        ("zt*(H1+H2)", (zt*tr0)%cm, dD), ("zt^2*H1H2", (((zt*zt)%cm)*piH)%cm, dD2),
        ("g25_0*(H1+H2)", (g25_0*tr0)%cm, dD), ("g25_0^2*H1H2", (((g25_0*g25_0)%cm)*piH)%cm, dD2),
        ("gR0*(H1+H2)", (gR0*tr0)%cm, dD), ("gR0^2*(H1+H2)", (((gR0*gR0)%cm)*tr0)%cm, dD),
        ("gR0^3*(H1+H2)", (((((gR0*gR0)%cm)*gR0)%cm)*tr0)%cm, dD),
        ("gR0^2*H1H2", (((gR0*gR0)%cm)*piH)%cm, dD2), ("gR0^6*H1H2", (((((((gR0*gR0)%cm)*gR0)%cm)**2)%cm)*piH)%cm, dD2),
        ("discG*(H1+H2)", (discG*tr0)%cm, dD), ("discG^2*H1H2", (((discG*discG)%cm)*piH)%cm, dD2),
        ("vartheta_R", num_thR, (zt*gR0)%cm),
        ("Ffer/gR0", Ffer, gR0), ("Ffer/f0", Ffer, f0), ("Ffer/zt", Ffer, zt), ("Ffer/g25_0", Ffer, g25_0),
        ("Ffer/I", Ffer, II), ("Ffer^2/discG", (Ffer*Ffer)%cm, discG), ("discG/Ffer^2", discG, (Ffer*Ffer)%cm),
        ("I^3/discG", (((II*II)%cm)*II)%cm, discG), ("discG/I^3", discG, (((II*II)%cm)*II)%cm),
        ("tbary^2/I", (tbary*tbary)%cm, II), ("tbary*gR0/I", (tbary*gR0)%cm, II),
        ("tau_Prem/bmt", tau_Prem, bmt), ("tau_Prem/Ffer", tau_Prem, Ffer),
        ("tau_Qrem/t", tau_Qrem, tj), ("tau_Qrem/Ffer", tau_Qrem, Ffer),
    ]
    # NEW: Pole-cancelled P(z)^2 h(z) and Q(z)^2 h(z) traces for k=0..3!
    for k in range(len(jm["tr_P2A"])):
        cands.append((f"tr_z{k}P2h", jm["tr_P2A"][k], dD))
        cands.append((f"tr_z{k}Q2h", jm["tr_Q2A"][k], dD))

    # NEW: Pole-subtracted weighted traces sum_{i=1}^4 var_i^k (h(z_i) - 1/(12*rho)) for k=0..3!
    for rn, rho in [("bmt", bmt), ("t", tj)]:
        rho2 = (rho*rho)%cm
        psi_num = (KL(144)*(rho2*piH)%cm - KL(12)*(((rho*tr0)%cm)*dD)%cm + dD2)%cm
        cands.extend([
            (f"{rn}*(H1+H2)", (rho*tr0)%cm, dD), (f"{rn}*H1H2", (rho*piH)%cm, dD2), (f"{rn}^2*H1H2", (rho2*piH)%cm, dD2),
            (f"Psi0_{rn}", psi_num, dD2), (f"Psi1_{rn}", psi_num, (rho*dD2)%cm), (f"Psi2_{rn}", psi_num, (rho2*dD2)%cm),
            (f"{rn}/discG", rho, discG), (f"discG/{rn}", discG, rho), (f"{rn}^2/discG", rho2, discG),
            (f"Ffer/{rn}", Ffer, rho), (f"Ffer^2/{rn}", (Ffer*Ffer)%cm, rho), (f"{rn}/Ffer^2", rho, (Ffer*Ffer)%cm),
        ])
        for k in range(4):
            # sum var_i^k (h(z_i) - 1/(12*rho)) = (12*rho*trA_k[k] - pk_v[k]*dD) / (12*rho*dD)!
            sub_k_num = (KL(12)*((rho*jm["trA_k"][k])%cm) - ((jm["pk_v"][k]*dD)%cm))%cm
            cands.append((f"wsub_{rn}_k{k}", sub_k_num, (KL(12)*((rho*dD)%cm))%cm))
            cands.append((f"{rn}*trA_k{k}", (rho*jm["trA_k"][k])%cm, dD))
            cands.append((f"discG*trA_k{k}", (discG*jm["trA_k"][k])%cm, dD))

    if is_inf:
        for k in range(4):
            cands.append((f"y*trA_k{k}", (ys*jm["trA_k"][k])%cm, dD))
        cands.extend([("y*tr0", (ys*tr0)%cm, dD), ("y^2*piH", (((ys*ys)%cm)*piH)%cm, dD2)])

    if is_P:
        Rc = (-RXL([KL(6)]) - Rs)%cm
        gRc0 = (f0 + ((f1 + ((f2 + ((f3 + ((zt*Rc)%cm))%cm)*Rc)%cm)*Rc)%cm)*Rc)%cm
        tbmt = (tj * bmt)%cm
        cands.extend([
            ("gRc0*(H1+H2)", (gRc0*tr0)%cm, dD), ("gRc0^2*H1H2", (((gRc0*gRc0)%cm)*piH)%cm, dD2),
            ("Ffer/gRc0", Ffer, gRc0), ("gRc0/bmt", gRc0, bmt), ("bmt/gRc0", bmt, gRc0),
            ("t/bmt", tj, bmt), ("bmt/t", bmt, tj),
            ("t*bmt*H1H2", (tbmt*piH)%cm, dD2),
            ("gR0^3/discG", (((gR0*gR0)%cm)*gR0)%cm, discG), ("discG/gR0^3", discG, (((gR0*gR0)%cm)*gR0)%cm),
            ("gR0^2*gRc0*(H1+H2)", ((((gR0*gR0)%cm)*gRc0)%cm*tr0)%cm, dD),
            ("gR0^3*gRc0*(H1+H2)", (((((gR0*gR0)%cm)*gR0)%cm)*gRc0)%cm*tr0%cm, dD),
            ("gR0^4*gRc0^2*H1H2", ((((((gR0*gR0)%cm)*(gR0*gR0)%cm)%cm)*((gRc0*gRc0)%cm))%cm*piH)%cm, dD2),
        ])
        for k in range(4):
            cands.append((f"gRc0*trA_k{k}", (gRc0*jm["trA_k"][k])%cm, dD))
            cands.append((f"gR0^3*gRc0*trA_k{k}", ((((((gR0*gR0)%cm)*gR0)%cm)*gRc0)%cm*jm["trA_k"][k])%cm, dD))
            cands.append((f"tbmt*trA_k{k}", (tbmt*jm["trA_k"][k])%cm, dD))
    return cands, ordx(dD2)

