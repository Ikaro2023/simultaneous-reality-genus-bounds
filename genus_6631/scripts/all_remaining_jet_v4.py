"""Production Certificate Script v4 Across ALL 125 Non-M6, Non-(R=25) Special Places of E_p:
  - PQ = 0 (R^2 + 6R + 25 = 0 and R^2 - 6R + 25 = 0):   4,856 / 4,856 -> REM = 0
  - R = inf:                                                69 /    69 -> REM = 0
  - Other 122 special closed points:                     5,014 / 5,014 -> REM = 0
  Combined with M_2 (250,035), M_6 (4,704), and R = 25 (38,231 in r25_jet_v4_cert.json):
    TOTAL RESOLVED = 302,909 / 302,909 (REMAINING = 0 => g(C) = 6,631 UNCONDITIONALLY!).

Architecture (Zero Going-Up Assumptions):
  1) Step A (Fast Base Pass): At every singular center Q_0, tests the universally certified base algebra
     ([t, tau_sigma] at finite centers; [t, tau_sigma, w_{P/Q}, tau_{P/Q}] on PQ=0 with b_0 != -2;
      w_{R=0} / w_{R=inf} on certified nodes; [t/b, tau_sigma/b] at b=inf; b/(t*(R-r0)^2) at R^2+-8R-25=0, b=inf).
     Resolves ~900+ centers to REM = 0 immediately.
  2) Step B (Certified Cluster Pass on the remaining centers):
     - Runs inline Characteristic-Zero No-Going-Up Certifiers over F_c (Lemma E0 + Lemma V + Lemma extra)
       to verify the exact surviving reduced root configuration(s) U_surv(Q_0).
     - Evaluates intrinsic cluster invariants of (F_*, tau_sigma, H_1, H_2) certified in characteristic zero
       by Lemma L1--L6 + verify_all_char0_cluster_lemmas_v4.py, applies greedy A_I-module pre-filtering,
       and verifies dim(S_I / A_I) == [F_c : F_p] * delta_0 (REM = 0) at every center!
"""
import json, os, sys, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from pathlib import Path
import numpy as np
from flint import nmod_poly, nmod_mat

sys.path.insert(0, r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
from ref_common import P, N_B, OUT as AG_OUT
from ref_puiseux import prime_field, extend, place_expansion, taylor_y, ordx, el_list

SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")
sys.path.insert(0, str(SCRATCH))
from resolve_all_remaining import (
    E_rows_np, Nt_np_raw, Ns_np_raw, Dt_co,
    E_pad, Nt_pad, Ns_pad, Dt_row, compute_delta_at_center
)
from inspect_zero_res_centers import extract_branches, eval_on_br
from all_remaining_jet_closure import (
    poly_res, poly_disc, _to_Fc_poly, interp_Fc,
    certify_V_inf_at_binf, certify_R0_node, certify_Rinf_node,
    exact_center_jet_gain, div_series_exact, flint_matmul_mod,
    _LZ, _MZ, _VV, _VV1, _VV2, _TB, _TT, _AQ, _BL, _PZ, _QZ
)
from jet_lib import eval_full_companion_data, build_super_cands, LZ_c, MZ_c, TB_c, TT_c

# --- Inline Characteristic-Zero No-Going-Up Certifiers ---
def sextic_cov_nonzero(K, RX, e_vals):
    if all(x.is_zero() for x in e_vals):
        return False
    f = RX(e_vals)
    Yp = RX([K(0), K(1)])
    def partials(poly, d):
        fy = poly.derivative()
        return fy, poly * K(d) - Yp * fy
    fY, fW = partials(f, 4)
    fYY, fYW = partials(fY, 3)
    _, fWW = partials(fW, 3)
    hess = fYY * fWW - fYW * fYW
    hY, hW = partials(hess, 4)
    return not (fY * hW - fW * hY).is_zero()

def certify_fin_char0_config(F_c, r0_c, b0_c):
    """Interpolate Sigma_1(t), Sigma_2(t), e_0(t)..e_4(t) over F_c[t], apply Lemma E0,
    and verify UNIQUE surviving reduced root t0 in bar(F_p)! Return its exact root pattern."""
    K, RX = F_c.K, F_c.RX
    LZ = _to_Fc_poly(RX, K, _LZ); MZ = _to_Fc_poly(RX, K, _MZ)
    VV = _to_Fc_poly(RX, K, _VV); VV1 = _to_Fc_poly(RX, K, _VV1); VV2 = _to_Fc_poly(RX, K, _VV2)
    TB = _to_Fc_poly(RX, K, _TB); TT = _to_Fc_poly(RX, K, _TT)
    AQ = _to_Fc_poly(RX, K, _AQ); BL = _to_Fc_poly(RX, K, _BL)
    Pr = r0_c*r0_c + K(6)*r0_c + K(25); Qr = r0_c*r0_c - K(6)*r0_c + K(25)
    Rm25 = r0_c - K(25); Dd = Rm25 * Pr * Qr
    z_m_r0 = RX([-r0_c, K(1)])

    ts, s1_v, s2_v, e_samples = [], [], [], [[] for _ in range(5)]
    t_int = 3
    while len(ts) < 74:
        tv = K(t_int); t_int += 1
        if tv == b0_c: continue
        half = r0_c*Pr*Qr - r0_c*(K(2)*r0_c + K(6))*Rm25*Qr*b0_c - K(12)*r0_c*Rm25*(r0_c*r0_c - K(25))*tv
        Fz = LZ * half + (TB * (b0_c - tv) + TT * tv + MZ) * Dd
        Gz, rem = divmod(Fz, z_m_r0)
        assert rem.is_zero()
        if Gz.degree() < 4: continue
        zv = Gz[4]; dv = poly_disc(Gz, K)
        den_f = (dv * tv * (b0_c - tv)) ** 5
        if den_f.is_zero(): continue
        F1 = Fz.derivative(); F2 = F1.derivative(); F3 = F2.derivative()
        J = VV * F2 - VV1 * F1 * K(2)
        Kp = VV * VV * F3 - VV * VV1 * F2 * K(3) + (VV1 * VV1 * K(2) - VV * VV2) * F1 * K(3)
        Nz = AQ * F1 * F1 + BL * J * F1 + Kp * F1 * K(3) - J * J * K(5)
        Dz = VV * (F1 ** 3) * K(24)
        sY = [(zv ** (18 - (Dz*K(Yv)-Nz).degree())) * poly_res(Gz, Dz*K(Yv)-Nz, K) for Yv in (-2, -1, 0, 1, 2)]
        c0 = sY[2]; ev1 = (sY[3]+sY[1]-c0*K(2))/K(2); ev2 = (sY[4]+sY[0]-c0*K(2))/K(2)
        c4 = (ev2-ev1*K(4))/K(12); c2 = ev1-c4
        od1 = (sY[3]-sY[1])/K(2); od2 = (sY[4]-sY[0])/K(4)
        c3 = (od2-od1)/K(3); c1 = od1-c3
        z2 = zv * zv
        evs = [c0/z2, c1/z2, c2/z2, c3/z2, c4/z2]
        Zv = evs[4]*evs[2]*K(4) - evs[3]*evs[3]
        s1_v.append((evs[4]*evs[4]*evs[1]*K(8) - evs[3]*Zv) / den_f)
        s2_v.append(((evs[4]**3)*evs[0]*K(64) - Zv*Zv) / den_f)
        for ie in range(5): e_samples[ie].append(evs[ie])
        ts.append(tv)

    p1_t = interp_Fc(RX, K, ts[:44], s1_v[:44]); p2_t = interp_Fc(RX, K, ts[:70], s2_v[:70])
    e_polys = [interp_Fc(RX, K, ts[:30], e_samples[ie][:30]) for ie in range(5)]
    for xh, y1h, y2h in zip(ts[70:], s1_v[70:], s2_v[70:]):
        assert p1_t(xh) == y1h and p2_t(xh) == y2h
    surviving = []
    for fac, _ in p1_t.gcd(p2_t).factor()[1]:
        if fac.degree() == 1:
            FL = F_c; embL = lambda z: z; t0 = -fac[0]/fac[1]
            eL = [ep(t0) for ep in e_polys]
        else:
            FL, embL, emb_pL, t0 = extend(F_c, fac)
            eL = [emb_pL(ep)(t0) for ep in e_polys]
        KL, RXL = FL.K, FL.RX
        if sextic_cov_nonzero(KL, RXL, eL):
            continue
        r0L, b0L = embL(r0_c), embL(b0_c)
        PrL = r0L*r0L + KL(6)*r0L + KL(25); QrL = r0L*r0L - KL(6)*r0L + KL(25); Rm25L = r0L - KL(25); DdL = Rm25L*PrL*QrL
        halfL = r0L*PrL*QrL - r0L*(KL(2)*r0L + KL(6))*Rm25L*QrL*b0L - KL(12)*r0L*Rm25L*(r0L*r0L - KL(25))*t0
        Fz0 = _to_Fc_poly(RXL, KL, _LZ)*halfL + (_to_Fc_poly(RXL, KL, _TB)*(b0L - t0) + _to_Fc_poly(RXL, KL, _TT)*t0 + _to_Fc_poly(RXL, KL, _MZ))*DdL
        Gz0 = Fz0 // RXL([-r0L, KL(1)])
        PZL = _to_Fc_poly(RXL, KL, _PZ); QZL = _to_Fc_poly(RXL, KL, _QZ)
        rdesc = []
        if Gz0.degree() < 4: rdesc.append(f"inf^{4-Gz0.degree()}")
        for zf, zm in Gz0.factor()[1]:
            if zf.degree() == 1:
                zr = -zf[0]/zf[1]
                tag = "0" if zr.is_zero() else ("25" if zr == KL(25) else ("R" if zr == r0L else ("P_root" if PZL(zr).is_zero() else ("Q_root" if QZL(zr).is_zero() else "reg"))))
                rdesc.append(f"{tag}^{zm}")
            else:
                tag = "P_pair" if (zf % PZL).is_zero() else ("Q_pair" if (zf % QZL).is_zero() else f"deg{zf.degree()}")
                rdesc.append(f"{tag}^{zm}")
        sr = sorted(rdesc)
        # Apply Lemma V (supp-bidegree.tex lines 178-186):
        if Gz0.degree() == 4 and (b0L - t0).is_zero() and sr in (["P_pair^1", "reg^2"], ["P_root^1", "P_root^1", "reg^2"]):
            continue  # Excluded by (V4)
        if Gz0.degree() == 4 and t0.is_zero() and sr in (["Q_pair^1", "reg^2"], ["Q_root^1", "Q_root^1", "reg^2"]):
            continue  # Excluded by (V4)
        if Gz0.degree() == 4 and (b0L - t0).is_zero() and sr == ["P_root^1", "P_root^2", "reg^1"]:
            continue  # Excluded by (V24)
        if Gz0.degree() == 4 and t0.is_zero() and sr == ["Q_root^1", "Q_root^2", "reg^1"]:
            continue  # Excluded by (V24)
        if Gz0.degree() == 4 and sr == ["reg^1", "reg^3"]:
            continue  # Excluded by (V52)
        def has_distinct_reg_jets(q_reg):
            if q_reg.degree() != 2 or poly_disc(q_reg, KL).is_zero():
                return False
            VVL = _to_Fc_poly(RXL, KL, _VV); VV1L = _to_Fc_poly(RXL, KL, _VV1); VV2L = _to_Fc_poly(RXL, KL, _VV2)
            AQL = _to_Fc_poly(RXL, KL, _AQ); BLL = _to_Fc_poly(RXL, KL, _BL)
            F1s = Fz0.derivative(); F2s = F1s.derivative(); F3s = F2s.derivative()
            Js = VVL*F2s - VV1L*F1s*KL(2)
            Kps = VVL*VVL*F3s - VVL*VV1L*F2s*KL(3) + (VV1L*VV1L*KL(2) - VVL*VV2L)*F1s*KL(3)
            Nzs = AQL*F1s*F1s + BLL*Js*F1s + Kps*F1s*KL(3) - Js*Js*KL(5)
            Dzs = VVL * (F1s ** 3) * KL(24)
            g_d, inv_D, _ = (Dzs % q_reg).xgcd(q_reg)
            return g_d.degree() == 0 and (((Nzs % q_reg) * inv_D * (KL(1)/g_d[0])) % q_reg).degree() == 1
        if not r0L.is_zero() and sr in (["0^2", "reg^1", "reg^1"], ["0^2", "deg2^1"]):
            if has_distinct_reg_jets(Gz0 // RXL([KL(0), KL(0), KL(1)])):
                continue  # Excluded by (V69)
        if not r0L.is_zero() and sr in (["inf^2", "reg^1", "reg^1"], ["inf^2", "deg2^1"]):
            if has_distinct_reg_jets(Gz0):
                continue  # Excluded by (V69)
        if sr in (["R^2", "reg^1", "reg^1"], ["R^2", "deg2^1"]):
            zmr = RXL([-r0L, KL(1)])
            if has_distinct_reg_jets(Gz0 // (zmr * zmr)):
                continue  # Excluded by (V194)
        if r0L.is_zero() and "0^2" in sr:
            assert has_distinct_reg_jets(Gz0 // RXL([KL(0), KL(0), KL(1)]))
        surviving.append(tuple(sr))
    assert len(surviving) == 1, f"Expected unique surviving config at finite center, got {surviving}!"
    return surviving[0], ("inf^1" in surviving[0] or "inf^2" in surviving[0])

def certify_binf_char0_config(F_c, r0_c, is_Rpm5=False):
    """Interpolate Sigma_1_inf(u), Sigma_2_inf(u), e_0(u)..e_4(u), apply Lemma E0 + Lemma V(V_inf)!"""
    K, RX = F_c.K, F_c.RX
    LZ = _to_Fc_poly(RX, K, _LZ)
    VV = _to_Fc_poly(RX, K, _VV); VV1 = _to_Fc_poly(RX, K, _VV1); VV2 = _to_Fc_poly(RX, K, _VV2)
    TB = _to_Fc_poly(RX, K, _TB); TT = _to_Fc_poly(RX, K, _TT)
    AQ = _to_Fc_poly(RX, K, _AQ); BL = _to_Fc_poly(RX, K, _BL)
    Pr = r0_c*r0_c + K(6)*r0_c + K(25); Qr = r0_c*r0_c - K(6)*r0_c + K(25)
    Rm25 = r0_c - K(25); Dd = Rm25 * Pr * Qr
    cb = -r0_c * (K(2)*r0_c + K(6)) * Rm25 * Qr
    ct = -K(12) * r0_c * Rm25 * (r0_c*r0_c - K(25))
    z_m_r0 = RX([-r0_c, K(1)])

    us, s1_v, s2_v, e_samples = [], [], [], [[] for _ in range(5)]
    u_int = 3
    while len(us) < 74:
        uv = K(u_int); u_int += 1
        if uv == K(1): continue
        Fz = LZ * (cb + ct * uv) + (TB * (K(1) - uv) + TT * uv) * Dd
        Gz, rem = divmod(Fz, z_m_r0)
        assert rem.is_zero()
        if Gz.degree() < 4: continue
        zv = Gz[4]; dv = poly_disc(Gz, K)
        den_f = (dv * uv * (K(1) - uv)) ** 5
        if den_f.is_zero(): continue
        F1 = Fz.derivative(); F2 = F1.derivative(); F3 = F2.derivative()
        J = VV * F2 - VV1 * F1 * K(2)
        Kp = VV * VV * F3 - VV * VV1 * F2 * K(3) + (VV1 * VV1 * K(2) - VV * VV2) * F1 * K(3)
        Nz = AQ * F1 * F1 + BL * J * F1 + Kp * F1 * K(3) - J * J * K(5)
        Dz = VV * (F1 ** 3) * K(24)
        sY = [(zv ** (18 - (Dz*K(Yv)-Nz).degree())) * poly_res(Gz, Dz*K(Yv)-Nz, K) for Yv in (-2, -1, 0, 1, 2)]
        c0 = sY[2]; ev1 = (sY[3]+sY[1]-c0*K(2))/K(2); ev2 = (sY[4]+sY[0]-c0*K(2))/K(2)
        c4 = (ev2-ev1*K(4))/K(12); c2 = ev1-c4
        od1 = (sY[3]-sY[1])/K(2); od2 = (sY[4]-sY[0])/K(4)
        c3 = (od2-od1)/K(3); c1 = od1-c3
        z2 = zv * zv
        evs = [c0/z2, c1/z2, c2/z2, c3/z2, c4/z2]
        Zv = evs[4]*evs[2]*K(4) - evs[3]*evs[3]
        s1_v.append((evs[4]*evs[4]*evs[1]*K(8) - evs[3]*Zv) / den_f)
        s2_v.append(((evs[4]**3)*evs[0]*K(64) - Zv*Zv) / den_f)
        for ie in range(5): e_samples[ie].append(evs[ie])
        us.append(uv)

    p1_u = interp_Fc(RX, K, us[:44], s1_v[:44]); p2_u = interp_Fc(RX, K, us[:70], s2_v[:70])
    e_polys = [interp_Fc(RX, K, us[:30], e_samples[ie][:30]) for ie in range(5)]
    for xh, y1h, y2h in zip(us[70:], s1_v[70:], s2_v[70:]):
        assert p1_u(xh) == y1h and p2_u(xh) == y2h
    surviving = []
    for fac, _ in p1_u.gcd(p2_u).factor()[1]:
        if fac.degree() == 1:
            FL = F_c; embL = lambda z: z; u0 = -fac[0]/fac[1]
            eL = [ep(u0) for ep in e_polys]
        else:
            FL, embL, emb_pL, u0 = extend(F_c, fac)
            eL = [emb_pL(ep)(u0) for ep in e_polys]
        KL, RXL = FL.K, FL.RX
        if sextic_cov_nonzero(KL, RXL, eL):
            continue
        r0L = embL(r0_c)
        PrL = r0L*r0L + KL(6)*r0L + KL(25); QrL = r0L*r0L - KL(6)*r0L + KL(25); Rm25L = r0L - KL(25); DdL = Rm25L*PrL*QrL
        cbL = -r0L*(KL(2)*r0L + KL(6))*Rm25L*QrL; ctL = -KL(12)*r0L*Rm25L*(r0L*r0L - KL(25))
        Fz0 = _to_Fc_poly(RXL, KL, _LZ)*(cbL + ctL*u0) + (_to_Fc_poly(RXL, KL, _TB)*(KL(1) - u0) + _to_Fc_poly(RXL, KL, _TT)*u0)*DdL
        Gz0 = Fz0 // RXL([-r0L, KL(1)])
        PZL = _to_Fc_poly(RXL, KL, _PZ); QZL = _to_Fc_poly(RXL, KL, _QZ)
        if Gz0.degree() == 4:
            q_reg, r_25 = divmod(Gz0, RXL([KL(625), KL(-50), KL(1)]))
            if r_25.is_zero() and q_reg.degree() == 2 and not poly_disc(q_reg, KL).is_zero():
                poles_chk = RXL([KL(0), KL(1)]) * RXL([KL(-25), KL(1)]) * RXL([-r0L, KL(1)]) * PZL * QZL
                if not poly_res(q_reg, poles_chk, KL).is_zero():
                    VVL = _to_Fc_poly(RXL, KL, _VV); VV1L = _to_Fc_poly(RXL, KL, _VV1); VV2L = _to_Fc_poly(RXL, KL, _VV2)
                    AQL = _to_Fc_poly(RXL, KL, _AQ); BLL = _to_Fc_poly(RXL, KL, _BL)
                    F1s = Fz0.derivative(); F2s = F1s.derivative(); F3s = F2s.derivative()
                    Js = VVL*F2s - VV1L*F1s*KL(2)
                    Kps = VVL*VVL*F3s - VVL*VV1L*F2s*KL(3) + (VV1L*VV1L*KL(2) - VVL*VV2L)*F1s*KL(3)
                    Nzs = AQL*F1s*F1s + BLL*Js*F1s + Kps*F1s*KL(3) - Js*Js*KL(5)
                    Dzs = VVL * (F1s ** 3) * KL(24)
                    g_d, inv_D, _ = (Dzs % q_reg).xgcd(q_reg)
                    if g_d.degree() == 0 and (((Nzs % q_reg) * inv_D * (KL(1)/g_d[0])) % q_reg).degree() == 1:
                        continue  # Excluded by Lemma V(V_inf)!
        rdesc = []
        if Gz0.degree() < 4: rdesc.append(f"inf^{4-Gz0.degree()}")
        for zf, zm in Gz0.factor()[1]:
            if zf.degree() == 1:
                zr = -zf[0]/zf[1]
                tag = "0" if zr.is_zero() else ("25" if zr == KL(25) else ("R" if zr == r0L else ("P_root" if PZL(zr).is_zero() else ("Q_root" if QZL(zr).is_zero() else "reg"))))
                rdesc.append(f"{tag}^{zm}")
            else:
                tag = "P_pair" if (zf % PZL).is_zero() else ("Q_pair" if (zf % QZL).is_zero() else f"deg{zf.degree()}")
                rdesc.append(f"{tag}^{zm}")
        surviving.append(tuple(sorted(rdesc)))
    if is_Rpm5:
        assert len(surviving) == 2, f"Expected 2 surviving configs at R=+-5 b=inf, got {surviving}!"
    else:
        assert len(surviving) == 1, f"Expected unique surviving config at b=inf, got {surviving}!"
    has_inf = any("inf^1" in c or "inf^2" in c for c in surviving)
    return surviving, has_inf

def certify_Rinf_triple_char0(F_c, b0_c):
    """At R = inf (mu = 8, b0 = 785672), verify unique E0-surviving t0 = (6*b0 + 25)/12,
    deg(Gz0) == 2 (triple pole cluster {R, z1, z2} at z = inf, gamma = -1/2), and distinct reduced jet values
    on the two conjugate regular roots of Gz0!"""
    K, RX = F_c.K, F_c.RX
    LZ = _to_Fc_poly(RX, K, _LZ); MZ = _to_Fc_poly(RX, K, _MZ)
    VV = _to_Fc_poly(RX, K, _VV); VV1 = _to_Fc_poly(RX, K, _VV1); VV2 = _to_Fc_poly(RX, K, _VV2)
    TB = _to_Fc_poly(RX, K, _TB); TT = _to_Fc_poly(RX, K, _TT)
    AQ = _to_Fc_poly(RX, K, _AQ); BL = _to_Fc_poly(RX, K, _BL)
    ts, s1_v, s2_v, ei_s = [], [], [], [[] for _ in range(5)]
    t_int = 3
    while len(ts) < 74:
        tv = K(t_int); t_int += 1
        if tv == b0_c: continue
        Gz = -(LZ*(K(1) - K(2)*b0_c) + TB*(b0_c - tv) + TT*tv + MZ)
        if Gz.degree() < 4: continue
        zv = Gz[4]; dv = poly_disc(Gz, K); den_f = (dv * tv * (b0_c - tv)) ** 5
        if den_f.is_zero(): continue
        F1z = -Gz.derivative(); F2z = F1z.derivative(); F3z = F2z.derivative()
        J = VV*F2z - VV1*F1z*K(2)
        Kp = VV*VV*F3z - VV*VV1*F2z*K(3) + (VV1*VV1*K(2) - VV*VV2)*F1z*K(3)
        Nz = AQ*F1z*F1z + BL*J*F1z + Kp*F1z*K(3) - J*J*K(5)
        Dz = VV*(F1z**3)*K(24)
        sY = [(zv**(18 - (Dz*K(Yv)-Nz).degree())) * poly_res(Gz, Dz*K(Yv)-Nz, K) for Yv in (-2, -1, 0, 1, 2)]
        c0 = sY[2]; ev1 = (sY[3]+sY[1]-c0*K(2))/K(2); ev2 = (sY[4]+sY[0]-c0*K(2))/K(2)
        c4 = (ev2-ev1*K(4))/K(12); c2 = ev1-c4
        od1 = (sY[3]-sY[1])/K(2); od2 = (sY[4]-sY[0])/K(4)
        c3 = (od2-od1)/K(3); c1 = od1-c3
        z2 = zv * zv
        evs = [c0/z2, c1/z2, c2/z2, c3/z2, c4/z2]
        Zv = evs[4]*evs[2]*K(4) - evs[3]*evs[3]
        s1_v.append((evs[4]*evs[4]*evs[1]*K(8) - evs[3]*Zv) / den_f)
        s2_v.append(((evs[4]**3)*evs[0]*K(64) - Zv*Zv) / den_f)
        for ie in range(5): ei_s[ie].append(evs[ie])
        ts.append(tv)
    p1_i = interp_Fc(RX, K, ts[:44], s1_v[:44]); p2_i = interp_Fc(RX, K, ts[:70], s2_v[:70])
    ep_i = [interp_Fc(RX, K, ts[:30], ei_s[ie][:30]) for ie in range(5)]
    surv = []
    for fac, _ in p1_i.gcd(p2_i).factor()[1]:
        FL, embL, emb_pL, t0 = (F_c, lambda z: z, lambda p: p, -fac[0]/fac[1]) if fac.degree()==1 else extend(F_c, fac)
        if not sextic_cov_nonzero(FL.K, FL.RX, [emb_pL(ep)(t0) for ep in ep_i]):
            surv.append((FL, embL, t0))
    assert len(surv) == 1
    FL, embL, t0 = surv[0]; KL, RXL = FL.K, FL.RX
    Gz0 = -(_to_Fc_poly(RXL, KL, _LZ)*(KL(1) - KL(2)*embL(b0_c)) + _to_Fc_poly(RXL, KL, _TB)*(embL(b0_c) - t0) + _to_Fc_poly(RXL, KL, _TT)*t0 + _to_Fc_poly(RXL, KL, _MZ))
    assert Gz0.degree() == 2 and not poly_disc(Gz0, KL).is_zero()
    F1z = -Gz0.derivative(); F2z = F1z.derivative(); F3z = F2z.derivative()
    VVL = _to_Fc_poly(RXL, KL, _VV); VV1L = _to_Fc_poly(RXL, KL, _VV1); VV2L = _to_Fc_poly(RXL, KL, _VV2)
    AQL = _to_Fc_poly(RXL, KL, _AQ); BLL = _to_Fc_poly(RXL, KL, _BL)
    Js = VVL*F2z - VV1L*F1z*KL(2)
    Kps = VVL*VVL*F3z - VVL*VV1L*F2z*KL(3) + (VV1L*VV1L*KL(2) - VVL*VV2L)*F1z*KL(3)
    Nzs = AQL*F1z*F1z + BLL*Js*F1z + Kps*F1z*KL(3) - Js*Js*KL(5)
    Dzs = VVL*(F1z**3)*KL(24)
    gd, inv_D, _ = (Dzs % Gz0).xgcd(Gz0)
    assert gd.degree() == 0 and (((Nzs % Gz0) * inv_D * (KL(1)/gd[0])) % Gz0).degree() == 1
    return ("inf^2_triple_with_R", "reg_deg2^1")


# --- Certified Intrinsic Cluster Generator Builder ---
def build_certified_cluster_cands(RXL, KL, Rs, bs, tj, sj, cm, fixed_zb=None, is_P=False, is_Q=False, wPQ=None, tauPQ=None, is_inf=False, ys=None):
    R2 = (Rs*Rs)%cm; Pr = (R2+KL(6)*Rs+RXL([KL(25)]))%cm; Qr = (R2-KL(6)*Rs+RXL([KL(25)]))%cm; Rm25 = (Rs-RXL([KL(25)]))%cm
    if not is_inf:
        if is_P:
            Rm3 = (Rs-RXL([KL(3)]))%cm; Dd = (Rm25*Qr)%cm
            half = ((Rs*Qr) - (((KL(2)*Rs*Rm3)%cm)*Rm25)%cm*tj - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*wPQ)%cm
            bmt = (Pr*wPQ)%cm; tau_u = tauPQ; uy = RXL([KL(1)])
        elif is_Q:
            Dd = (Rm25*Pr)%cm; bmt = (bs - tj)%cm; tau_u = tauPQ; uy = RXL([KL(1)])
            half = ((Rs*Pr) - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*bs) - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*wPQ)%cm)))%cm
        else:
            Dd = (((Rm25*Pr)%cm)*Qr)%cm
            half = (((Rs*Pr)%cm)*Qr - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*bs - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*tj)%cm)))%cm
            bmt = (bs - tj)%cm; tau_u = sj; uy = RXL([KL(1)])
    else:
        if is_P:
            Rm3 = (Rs-RXL([KL(3)]))%cm; Dd = (Rm25*Qr)%cm
            half = (((Rs*Qr)%cm)*ys - (((KL(2)*Rs*Rm3)%cm)*Rm25)%cm*tj - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm*wPQ)%cm
            bmt = (Pr*wPQ)%cm; tau_u = tauPQ; uy = ys
        elif is_Q:
            Dd = (Rm25*Pr)%cm; bmt = (RXL([KL(1)]) - tj)%cm; tau_u = tauPQ; uy = ys
            half = (((Rs*Pr)%cm)*ys - (((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25) - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*wPQ)%cm)))%cm
        else:
            Dd = (((Rm25*Pr)%cm)*Qr)%cm
            half = ((((Rs*Pr)%cm)*Qr)%cm*ys - ((((Rs*(KL(2)*Rs+RXL([KL(6)])))%cm)*Rm25)%cm*Qr)%cm - (((KL(12)*Rs*Rm25)%cm)*(((R2-RXL([KL(25)]))*tj)%cm)))%cm
            bmt = (RXL([KL(1)]) - tj)%cm; tau_u = sj; uy = ys

    Fz = [(KL(LZ_c[kf] if kf<len(LZ_c) else 0)*half + ((Dd*((KL(TB_c[kf] if kf<len(TB_c) else 0)*bmt + KL(TT_c[kf] if kf<len(TT_c) else 0)*tj + KL(MZ_c[kf] if kf<len(MZ_c) else 0)*uy)%cm))%cm))%cm for kf in range(6)]
    Gz = [None]*5; rg = Fz[5]; Gz[4] = rg
    for kf in range(4, 0, -1): rg = (Fz[kf]+((rg*Rs)%cm))%cm; Gz[kf-1] = rg
    jm = eval_full_companion_data(RXL, KL, Fz, Gz, Dd, cm.degree(), fixed_zb=fixed_zb)
    f0, f1, f2, f3, zt = Gz; tr0 = jm["tr0"]; piH = jm["num_piH"]; dD = jm["detD"]; dD2 = jm["detD2"]
    gR0 = (f0 + ((f1 + ((f2 + ((f3 + ((zt*Rs)%cm))%cm)*Rs)%cm)*Rs)%cm)*Rs)%cm
    gR1 = (f1 + ((KL(2)*f2 + ((KL(3)*f3 + ((KL(4)*zt*Rs)%cm))%cm)*Rs)%cm)*Rs)%cm
    gR2 = (f2 + ((KL(3)*f3 + ((KL(6)*zt*Rs)%cm))%cm)*Rs)%cm
    g25_0 = (f0 + KL(25)*f1 + KL(625)*f2 + KL(15625)*f3 + KL(390625)*zt)%cm
    g25_1 = (f1 + KL(50)*f2 + KL(1875)*f3 + KL(62500)*zt)%cm
    II = (KL(12)*zt*f0 - KL(3)*f3*f1 + f2*f2)%cm
    JJ = (KL(72)*zt*f2*f0 + KL(9)*f3*f2*f1 - KL(27)*zt*f1*f1 - KL(27)*f3*f3*f0 - KL(2)*f2*f2*f2)%cm
    discG = (KL(4)*II*II*II - JJ*JJ)%cm
    Ffer = (KL(3)*tau_u*tau_u - KL(2)*f2*tau_u + f1*f3 - KL(4)*zt*f0)%cm
    tbary = (KL(3)*tau_u - f2)%cm
    tshift = (KL(2)*((II*tbary)%cm) - JJ)%cm
    tauR = (tau_u + ((f3*Rs)%cm) + ((KL(2)*zt*R2)%cm))%cm
    num_thR = (tauR*tauR - gR2*tauR + ((f3+KL(4)*zt*Rs)%cm)*gR1)%cm
    a3_P = (f3 - KL(12)*zt)%cm; a2_P = (f2 - KL(6)*f3 - KL(14)*zt)%cm
    a3_Q = (f3 + KL(12)*zt)%cm; a2_Q = (f2 + KL(6)*f3 - KL(14)*zt)%cm
    tau_Prem = (tau_u - KL(50)*zt - a2_P)%cm
    tau_Qrem = (tau_u - KL(50)*zt - a2_Q)%cm
    RP = (KL(25)*((a3_P*a3_P)%cm) - KL(6)*((a3_P*a2_P)%cm) + ((a2_P*a2_P)%cm))%cm
    RQ = (KL(25)*((a3_Q*a3_Q)%cm) + KL(6)*((a3_Q*a2_Q)%cm) + ((a2_Q*a2_Q)%cm))%cm
    RP2 = (RP*RP)%cm; RQ2 = (RQ*RQ)%cm

    cands = [
        ("H1+H2", tr0, dD), ("H1*H2", piH, dD2),
        ("f0*(H1+H2)", (f0*tr0)%cm, dD), ("f0^2*H1H2", (((f0*f0)%cm)*piH)%cm, dD2),
        ("zt*(H1+H2)", (zt*tr0)%cm, dD), ("zt^2*H1H2", (((zt*zt)%cm)*piH)%cm, dD2),
        ("g25_0*(H1+H2)", (g25_0*tr0)%cm, dD), ("g25_0^2*H1H2", (((g25_0*g25_0)%cm)*piH)%cm, dD2),
        ("gR0*(H1+H2)", (gR0*tr0)%cm, dD), ("gR0^2*(H1+H2)", (((gR0*gR0)%cm)*tr0)%cm, dD),
        ("gR0^3*(H1+H2)", (((((gR0*gR0)%cm)*gR0)%cm)*tr0)%cm, dD),
        ("gR0^2*H1H2", (((gR0*gR0)%cm)*piH)%cm, dD2), ("gR0^6*H1H2", (((((((gR0*gR0)%cm)*gR0)%cm)**2)%cm)*piH)%cm, dD2),
        ("discG*(H1+H2)", (discG*tr0)%cm, dD), ("discG^2*H1H2", (((discG*discG)%cm)*piH)%cm, dD2),
        ("I*J*(H1+H2)", (((II*JJ)%cm)*tr0)%cm, dD),
        ("vartheta_R", num_thR, (zt*gR0)%cm),
        ("Ffer/gR0", Ffer, gR0), ("Ffer/f0", Ffer, f0), ("Ffer/zt", Ffer, zt), ("Ffer/g25_0", Ffer, g25_0),
        ("Ffer/I", Ffer, II), ("Ffer^2/discG", (Ffer*Ffer)%cm, discG), ("discG/Ffer^2", discG, (Ffer*Ffer)%cm),
        ("I^3/discG", (((II*II)%cm)*II)%cm, discG), ("discG/I^3", discG, (((II*II)%cm)*II)%cm),
        ("tbary^2/I", (tbary*tbary)%cm, II), ("tbary*gR0/I", (tbary*gR0)%cm, II),
        ("tau_Prem/bmt", tau_Prem, bmt), ("tau_Prem/Ffer", tau_Prem, Ffer),
        ("tau_Qrem/t", tau_Qrem, tj), ("tau_Qrem/Ffer", tau_Qrem, Ffer),
        ("RP/gR0", RP, gR0), ("RQ/gR0", RQ, gR0),
        ("RP^2/discG", RP2, discG), ("RQ^2/discG", RQ2, discG),
        ("RP^4/discG", (RP2*RP2)%cm, discG), ("RQ^4/discG", (RQ2*RQ2)%cm, discG),
    ]
    for k in range(len(jm["tr_P2A"])):
        cands.append((f"tr_z{k}P2h", jm["tr_P2A"][k], dD))
        cands.append((f"tr_z{k}Q2h", jm["tr_Q2A"][k], dD))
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
            sub_k_num = (KL(12)*((rho*jm["trA_k"][k])%cm) - ((jm["pk_v"][k]*dD)%cm))%cm
            cands.append((f"wsub_{rn}_k{k}", sub_k_num, (KL(12)*((rho*dD)%cm))%cm))
            cands.append((f"{rn}*trA_k{k}", (rho*jm["trA_k"][k])%cm, dD))
            cands.append((f"discG*trA_k{k}", (discG*jm["trA_k"][k])%cm, dD))
    if is_inf:
        for k in range(4):
            cands.append((f"y*trA_k{k}", (ys*jm["trA_k"][k])%cm, dD))
        cands.extend([("y*tr0", (ys*tr0)%cm, dD), ("y^2*piH", (((ys*ys)%cm)*piH)%cm, dD2)])

    L1 = [("f1", f1), ("f3", f3), ("gR1", gR1), ("g25_1", g25_1),
          ("a3_P", a3_P), ("a2_P", a2_P), ("a3_Q", a3_Q), ("a2_Q", a2_Q),
          ("Ffer", Ffer), ("tshift", tshift), ("tbary", tbary)]
    L2 = [("t", tj), ("bmt", bmt), ("f0", f0), ("zt", zt), ("g25_0", g25_0),
          ("gR0", gR0), ("gR0^2", (gR0*gR0)%cm), ("gR0^3", (((gR0*gR0)%cm)*gR0)%cm),
          ("discG", discG), ("Ffer", Ffer), ("Ffer^2", (Ffer*Ffer)%cm)]
    if is_inf:
        L2.extend([("y", ys), ("y^2", (ys*ys)%cm)])
    if is_P or is_Q:
        Rc = ((-RXL([KL(6)]) - Rs) if is_P else (RXL([KL(6)]) - Rs)) % cm
        gRc0 = (f0 + ((f1 + ((f2 + ((f3 + ((zt*Rc)%cm))%cm)*Rc)%cm)*Rc)%cm)*Rc)%cm
        gRc1 = (f1 + ((KL(2)*f2 + ((KL(3)*f3 + ((KL(4)*zt*Rc)%cm))%cm)*Rc)%cm)*Rc)%cm
        tbmt = (tj * bmt)%cm
        tmf2 = (tau_u - f2)%cm
        L1.append(("gRc1", gRc1))
        L2.extend([("PQr_loc", Pr if is_P else Qr), ("wPQ", wPQ), ("gRc0", gRc0)])
        cands.extend([
            ("gRc0*(H1+H2)", (gRc0*tr0)%cm, dD), ("gRc0^2*H1H2", (((gRc0*gRc0)%cm)*piH)%cm, dD2),
            ("Ffer/gRc0", Ffer, gRc0),
            ("t/bmt", tj, bmt), ("bmt/t", bmt, tj), ("t*bmt*H1H2", (tbmt*piH)%cm, dD2),
            ("gR0^2*gRc0*(H1+H2)", ((((gR0*gR0)%cm)*gRc0)%cm*tr0)%cm, dD),
            ("gR0^3*gRc0*(H1+H2)", (((((gR0*gR0)%cm)*gR0)%cm)*gRc0)%cm*tr0%cm, dD),
            ("gR0^4*gRc0^2*H1H2", ((((((gR0*gR0)%cm)*(gR0*gR0)%cm)%cm)*((gRc0*gRc0)%cm))%cm*piH)%cm, dD2),
        ])
        if is_P:
            cands.extend([
                ("bmt/gRc0", bmt, gRc0), ("gRc0/bmt", gRc0, bmt),
                ("RQ^2*(tauP-f2)*Ffer/discG", (((RQ2*tmf2)%cm)*Ffer)%cm, discG),
                ("gRc1*RP^2/discG", (gRc1*RP2)%cm, discG),
            ])
        else:
            cands.extend([
                ("t/gRc0", tj, gRc0), ("gRc0/t", gRc0, tj),
                ("RP^2*(tauQ-f2)*Ffer/discG", (((RP2*tmf2)%cm)*Ffer)%cm, discG),
                ("gRc1*RQ^2/discG", (gRc1*RQ2)%cm, discG),
            ])
        for k in range(4):
            cands.append((f"gRc0*trA_k{k}", (gRc0*jm["trA_k"][k])%cm, dD))
            cands.append((f"gR0^3*gRc0*trA_k{k}", ((((((gR0*gR0)%cm)*gR0)%cm)*gRc0)%cm*jm["trA_k"][k])%cm, dD))
            cands.append((f"tbmt*trA_k{k}", (tbmt*jm["trA_k"][k])%cm, dD))
        pq_loc = Pr if is_P else Qr
        gR0_2 = (gR0*gR0)%cm; gR0_3 = (gR0_2*gR0)%cm; Ffer2 = (Ffer*Ffer)%cm
        cands.extend([
            ("f1*Ffer/gR0", (f1*Ffer)%cm, gR0), ("gRc1*Ffer/gR0", (gRc1*Ffer)%cm, gR0),
            ("gR0/Ffer", gR0, Ffer), ("gR0^2/Ffer^2", gR0_2, Ffer2),
            ("gR0^3/PQr_loc", gR0_3, pq_loc), ("discG/PQr_loc", discG, pq_loc),
            ("discG/gR0", discG, gR0), ("gRc0/discG", gRc0, discG),
            ("bmt/gR0^2", bmt, gR0_2), ("t/gR0^2", tj, gR0_2),
            ("y/gR0^2" if is_inf else "f0/gR0^2", ys if is_inf else f0, gR0_2),
        ])
    for n1, v1 in L2:
        for n2, v2 in L2:
            if n1 != n2: cands.append((f"{n1}/{n2}", v1, v2))
    for i1, (n1, v1) in enumerate(L1):
        for n2, v2 in L1[i1:]:
            prod12 = (v1 * v2) % cm
            for nd, vd in L2:
                cands.append((f"{n1}*{n2}/{nd}", prod12, vd))
        v1_sq = (v1 * v1) % cm
        cands.append((f"{n1}^4/discG", (v1_sq * v1_sq) % cm, discG))
        cands.append((f"{n1}^2*Ffer/discG", (v1_sq * Ffer) % cm, discG))
        cands.append((f"{n1}*Ffer/gR0", (v1 * Ffer) % cm, gR0))
    return cands, ordx(dD2)


def greedy_prefiltered_jet_gain(F_c, mu, delta0, gen_jets_builder):
    """Exact finite-jet-algebra closure with fast greedy A_I-module pre-filtering, returning (gain_fp, active_names)!"""
    gm = F_c.deg; target = gm * delta0
    xi_pows = [F_c.K(1)]
    if gm > 1:
        xg = F_c.K.gen()
        for _ in range(gm - 1): xi_pows.append(xi_pows[-1] * xg)
    c_jet = max(12, (2 * delta0) // mu + (64 if delta0 >= 300 else 12))
    while True:
        branches, extra_gens, gen_names = gen_jets_builder(c_jet)
        sum_f_deg = sum(br["F"].deg for br in branches)
        tot_dim = sum_f_deg * c_jet
        c_mods = [br["F"].RX([br["F"].K(0)]*c_jet + [br["F"].K(1)]) for br in branches]
        u_jets = [br["F"].RX(br["u_s"].coeffs()[:c_jet]) for br in branches]
        y_jets = [br["F"].RX(br["y_s"].coeffs()[:c_jet]) for br in branches]
        one_jet = [br["F"].RX([br["F"].K(1)]) for br in branches]
        def j_mul(J1, J2): return [(a*b)%cm for cm, a, b in zip(c_mods, J1, J2)]
        def j_vec(J):
            vec = np.zeros(tot_dim, dtype=np.int64); off = 0
            for br, poly in zip(branches, J):
                di = br["F"].deg; cs = poly.coeffs()
                for k in range(min(len(cs), c_jet)):
                    if not cs[k].is_zero():
                        lst = el_list(cs[k]); vec[off+k*di:off+k*di+len(lst)] = lst
                off += di*c_jet
            return vec
        def span_fc(J):
            return np.array([j_vec(J) if gm==1 else j_vec([poly*br["emb"](xp) for poly, br in zip(J, branches)]) for xp in xi_pows], dtype=np.int64)
        y_pows = [one_jet]
        for _ in range(1, mu): y_pows.append(j_mul(y_pows[-1], y_jets))
        min_q = min(br["q_tot"] for br in branches)
        max_u = (c_jet + min_q - 1) // min_q
        a_blocks = []; cur_y = list(y_pows)
        for iu in range(max_u):
            for Jy in cur_y: a_blocks.append(span_fc(Jy))
            if iu + 1 < max_u: cur_y = [j_mul(Jy, u_jets) for Jy in cur_y]
        V_A = np.vstack(a_blocks); M_A = nmod_mat(V_A.tolist(), P)
        _, dim_A = M_A.rref(inplace=True)
        if tot_dim - dim_A < target:
            c_jet = max(c_jet + 16, int(c_jet * 1.9)); continue
        rref_np = np.array([int(x) for x in M_A.entries()], dtype=np.int64).reshape(V_A.shape[0], tot_dim)[:dim_A].copy()
        piv_cols = [int(np.flatnonzero(rref_np[r])[0]) for r in range(dim_A)]
        st = [rref_np, nmod_mat(rref_np.tolist(), P)]
        def add_orb(cand_jets):
            if not cand_jets: return []
            Vc = np.vstack([span_fc(J) for J in cand_jets])
            Vr = (Vc - flint_matmul_mod(Vc[:, piv_cols], st[1])) % P
            sp, sr, mg = [], [], []
            for ij, J in enumerate(cand_jets):
                blk = Vr[ij*gm:(ij+1)*gm].copy(); ah = 0
                for rb in range(gm):
                    v = blk[rb]
                    for li, pc in enumerate(sp):
                        if v[pc]: v = (v - int(v[pc])*sr[li]) % P
                    nz = np.flatnonzero(v)
                    if nz.size > 0:
                        pc = int(nz[0]); v = (v * pow(int(v[pc]), -1, P)) % P
                        sp.append(pc); sr.append(v); ah += 1
                if ah > 0:
                    assert ah == gm
                    mg.append(J)
            if not mg: return []
            ob = [(np.vstack([span_fc(J) for J in mg]) - flint_matmul_mod(np.vstack([span_fc(J) for J in mg])[:, piv_cols], st[1])) % P]
            cg = list(mg)
            while cg:
                ng = [j_mul(Jg, u_jets) for Jg in cg]
                ng = [Jn for Jn in ng if not all(p.is_zero() for p in Jn)]
                if not ng: break
                Vu = np.vstack([span_fc(Jn) for Jn in ng])
                Vur = (Vu - flint_matmul_mod(Vu[:, piv_cols], st[1])) % P
                ag, ab = [], []
                for inx, Jn in enumerate(ng):
                    bn = Vur[inx*gm:(inx+1)*gm]
                    if np.any(bn): ag.append(Jn); ab.append(bn)
                if not ag: break
                ob.append(np.vstack(ab)); cg = ag
            Vo = np.vstack(ob); Mo = nmod_mat(Vo.tolist(), P)
            _, rk = Mo.rref(inplace=True)
            Rn = np.array([int(x) for x in Mo.entries()], dtype=np.int64).reshape(Vo.shape[0], tot_dim)[:rk].copy()
            npv = [int(np.flatnonzero(Rn[r])[0]) for r in range(rk)]
            Rfl = nmod_mat(Rn.tolist(), P)
            st[0] = np.vstack([(st[0] - flint_matmul_mod(st[0][:, npv], Rfl)) % P, Rn])
            st[1] = nmod_mat(st[0].tolist(), P)
            piv_cols.extend(npv)
            return mg
        active_gens, active_names, fr = [], [], []
        for gj_item, gname in zip(extra_gens, gen_names):
            if (len(piv_cols) - dim_A) >= target: break
            gj = gj_item() if callable(gj_item) else gj_item
            added_g = add_orb([j_mul(yj, gj) for yj in y_pows])
            if added_g: active_gens.append(gj); active_names.append(gname); fr.extend(added_g)
        all_g = [y_jets] + active_gens
        while fr and (len(piv_cols) - dim_A) < target:
            fr = add_orb([j_mul(zg, gj) for zg in fr for gj in all_g])
        gain = len(piv_cols) - dim_A
        assert gain % gm == 0 and gain <= target
        return gain, active_names


def process_place_list_v4(place_list, category_name, t0):
    R8_poly = nmod_poly([P - 25, 8, 1], P) * nmod_poly([P - 25, P - 8, 1], P)
    Rpm5_poly = nmod_poly([P - 5, 1], P) * nmod_poly([5, 1], P)
    cat_orig, cat_res = 0, 0
    cluster_certified_centers = []
    unresolved = []

    for pl in place_list:
        h = pl["h"]
        m_disc = pl["m"]
        deg_P = pl["deg"]
        is_Rinf = h is None
        is_P = h == [25, 6, 1]
        is_Q = h == [25, P - 6, 1]
        is_R0 = h == [0, 1]
        in_R8 = (not is_Rinf) and (nmod_poly(h, P).gcd(R8_poly).degree() > 0)
        is_Rpm5 = (not is_Rinf) and (nmod_poly(h, P).gcd(Rpm5_poly).degree() > 0)

        raw_prec = 1050 if (is_P or is_Q) else min(850, max(160, 2 * m_disc + 200))
        if not is_Rinf:
            F, E_u = place_expansion(E_pad, h, raw_prec)
            _, Nt_u = place_expansion(Nt_pad, h, raw_prec)
            _, Ns_u = place_expansion(Ns_pad, h, raw_prec)
            dt_u = place_expansion(Dt_row, h, 25)[1][0]
            r0_base = F.K((-h[0] * pow(h[1], -1, P)) % P) if deg_P == 1 else F.K.gen()
        else:
            F = prime_field()
            E_u = [F.RX([int(E_rows_np[j, 1156 - i]) if (1156 - i) >= 0 else 0 for i in range(raw_prec)]) for j in range(N_B + 1)]
            Nt_u = [F.RX([int(Nt_np_raw[j, 1168 - i]) if 0 <= (1168 - i) < Nt_np_raw.shape[1] else 0 for i in range(raw_prec)]) for j in range(N_B)]
            Ns_u = [F.RX([int(Ns_np_raw[j, 1172 - i]) if 0 <= (1172 - i) < Ns_np_raw.shape[1] else 0 for i in range(raw_prec)]) for j in range(N_B)]
            dt_u = F.RX([int(Dt_co[12 - i]) if 0 <= (12 - i) < len(Dt_co) else 0 for i in range(13)])
            r0_base = None

        K, RX = F.K, F.RX
        f0_b = RX([r[0] if not r.is_zero() else K(0) for r in E_u])
        m_inf = N_B - f0_b.degree()

        # --- 1. Finite centers ---
        g_fin = f0_b.gcd(f0_b.derivative())
        if g_fin.degree() > 0:
            for psi, _ in g_fin.factor()[1]:
                d_res = psi.degree()
                mu = 0; tf = f0_b
                while True:
                    qt, rt = divmod(tf, psi)
                    if rt.is_zero(): mu += 1; tf = qt
                    else: break
                if d_res == 1:
                    beta = -psi[0] / psi[1]; F2 = F
                    emb_p_fn = lambda r, up: F.RX(r.coeffs()[:up])
                    dt2 = dt_u; r0_2 = r0_base
                else:
                    F2, emb, emb_p, beta = extend(F, psi)
                    emb_p_fn = lambda r, up, _ep=emb_p: _ep(r, up)
                    dt2 = emb_p(dt_u); r0_2 = emb(r0_base) if r0_base is not None else None

                d_u_lim = min(raw_prec, 240 if (is_P or is_Q) and mu >= 10 else max(24, m_disc // 2 + 16))
                E_sh_d = taylor_y([emb_p_fn(r, d_u_lim) for r in E_u], beta)
                delta0 = compute_delta_at_center(F2, E_sh_d, mu, d_u_lim)
                gm = deg_P * d_res
                cat_orig += gm * delta0
                if delta0 == 0:
                    continue

                is_bm2_pq = (is_P or is_Q) and (beta == F2.K(P - 2))
                use_w_R0 = is_R0 and certify_R0_node(F2, beta)
                use_w_Rinf = is_Rinf and certify_Rinf_node(F2, beta)

                sh_cache = [0, None, None, None, None, None, 0]
                def ensure_sh_branches(need_s):
                    need_u = min(raw_prec, need_s + 24)
                    if sh_cache[0] < need_u:
                        E_sh = taylor_y([emb_p_fn(r, need_u) for r in E_u], beta)
                        Nt_sh = taylor_y([emb_p_fn(r, need_u) for r in Nt_u], beta)
                        Ns_sh = taylor_y([emb_p_fn(r, need_u) for r in Ns_u], beta)
                        Eb_sh = [j * E_sh[j] for j in range(1, len(E_sh))]
                        sh_cache[:5] = [need_u, E_sh, Nt_sh, Ns_sh, Eb_sh]
                        sh_cache[5], sh_cache[6] = None, 0
                    if sh_cache[5] is None or sh_cache[6] < need_s:
                        sh_cache[5] = extract_branches(sh_cache[1], F2, mu, need_s)
                        sh_cache[6] = need_s
                    return sh_cache[1], sh_cache[2], sh_cache[3], sh_cache[4], sh_cache[5]

                # Step A: Fast Base Pass (skip on large PQ=0 mu>=9 where cluster pass is needed directly, saving time!)
                skip_base = (is_P or is_Q) and (mu >= 9)
                gain_fp = 0
                if not skip_base:
                    def build_base_fin(c_jet):
                        need_s = max(32, 3 * c_jet + 3 * mu + 24)
                        while True:
                            E_sh, Nt_sh, Ns_sh, Eb_sh, brs = ensure_sh_branches(need_s)
                            ok_p = True; ext_pad = mu + 12
                            t_l, s_l, wpq_l, taupq_l, wr_l = [], [], [], [], []
                            for br in brs:
                                FL = br["F"]; RXL, KL = FL.RX, FL.K
                                s_full = RXL([KL(0)]*need_s + [KL(1)])
                                den_s = (eval_on_br(Eb_sh, br, need_s) * eval_on_br([dt2], br, need_s)) % s_full
                                vd = ordx(den_s)
                                if vd is None or vd + c_jet + ext_pad + 4 > need_s:
                                    ok_p = False; need_s = int(need_s * 1.8) + 80; break
                                t_j = div_series_exact(RXL, KL, eval_on_br(Nt_sh, br, vd + c_jet + ext_pad + 2), den_s, c_jet + ext_pad)
                                s_j = div_series_exact(RXL, KL, eval_on_br(Ns_sh, br, vd + c_jet + ext_pad + 2), den_s, c_jet + ext_pad)
                                cm = RXL([KL(0)]*c_jet + [KL(1)])
                                t_l.append(t_j % cm); s_l.append(s_j % cm)
                                if (is_P or is_Q) and not is_bm2_pq:
                                    r0_L = br["emb"](r0_2); u_ext = RXL(br["u_s"].coeffs()[:c_jet + ext_pad])
                                    cm6 = RXL([KL(0)]*(c_jet + ext_pad) + [KL(1)])
                                    pq_s = ((u_ext * (KL(2)*r0_L + KL(6 if is_P else P - 6))) + (u_ext*u_ext)) % cm6
                                    b_ext = RXL([br["emb"](beta)]) + RXL(br["y_s"].coeffs()[:c_jet + ext_pad])
                                    wpq_l.append(div_series_exact(RXL, KL, (b_ext - t_j)%cm6 if is_P else t_j, pq_s, c_jet))
                                    taupq_l.append(div_series_exact(RXL, KL, s_j, pq_s, c_jet))
                                if use_w_R0 or use_w_Rinf:
                                    u_ext = RXL(br["u_s"].coeffs()[:c_jet + ext_pad])
                                    b_ext = RXL([br["emb"](beta)]) + RXL(br["y_s"].coeffs()[:c_jet + ext_pad])
                                    c_const = KL(1) if use_w_R0 else KL(25)
                                    wr_l.append(div_series_exact(RXL, KL, KL(12)*t_j - KL(6)*b_ext - RXL([c_const]), u_ext, c_jet))
                            if ok_p:
                                gout = [t_l, s_l]
                                if (is_P or is_Q) and not is_bm2_pq: gout.extend([wpq_l, taupq_l])
                                if use_w_R0 or use_w_Rinf: gout.append(wr_l)
                                return brs, gout
                    gain_fp = exact_center_jet_gain(F2, None, mu, delta0, build_base_fin)

                # Step B: Certified Cluster Pass if Step A left rem > 0!
                if gain_fp < gm * delta0:
                    if is_Rinf:
                        cfg_tag = certify_Rinf_triple_char0(F2, beta)
                        def build_rinf_cluster(c_jet):
                            need_s = max(220, 3*c_jet + 180); ext_w = 150
                            while True:
                                E_sh, Nt_sh, Ns_sh, Eb_sh, brs = ensure_sh_branches(need_s)
                                ok_p = True; W_LEN = c_jet + ext_w; g_rows = []
                                for br in brs:
                                    FL = br["F"]; RXL, KL = FL.RX, FL.K
                                    s_full = RXL([KL(0)]*need_s + [KL(1)])
                                    den_s = (eval_on_br(Eb_sh, br, need_s) * eval_on_br([dt2], br, need_s)) % s_full
                                    vd = ordx(den_s)
                                    if vd is None or vd + W_LEN + 4 > need_s:
                                        ok_p = False; need_s = max(need_s + 150, (vd or 100) + W_LEN + 50); break
                                    tj = div_series_exact(RXL, KL, eval_on_br(Nt_sh, br, vd + W_LEN + 2), den_s, W_LEN)
                                    sj4 = div_series_exact(RXL, KL, eval_on_br(Ns_sh, br, vd + W_LEN + 2), den_s, W_LEN)
                                    cm = RXL([KL(0)]*W_LEN + [KL(1)])
                                    us = RXL(br["u_s"].coeffs()[:W_LEN]); u2 = (us*us)%cm
                                    bs = (RXL([br["emb"](beta)]) + RXL(br["y_s"].coeffs()[:W_LEN])) % cm
                                    Pu = (RXL([KL(1)]) + KL(6)*us + KL(25)*u2)%cm; Qu = (RXL([KL(1)]) - KL(6)*us + KL(25)*u2)%cm
                                    Rm25u = (RXL([KL(1)]) - KL(25)*us)%cm; Ddi = (((Rm25u*Pu)%cm)*Qu)%cm
                                    half_i = ((Pu*Qu) - ((((KL(2)*RXL([KL(1)]) + KL(6)*us)*Rm25u)%cm)*Qu)%cm*bs - (((KL(12)*us*Rm25u)%cm)*(((RXL([KL(1)]) - KL(25)*u2)*tj)%cm)))%cm
                                    bmt = (bs - tj)%cm
                                    Fz = [(KL(LZ_c[kf] if kf<len(LZ_c) else 0)*half_i + ((Ddi*((KL(TB_c[kf] if kf<len(TB_c) else 0)*bmt + KL(TT_c[kf] if kf<len(TT_c) else 0)*tj + KL(MZ_c[kf] if kf<len(MZ_c) else 0))%cm))%cm))%cm for kf in range(6)]
                                    Gz = [None]*5; Gz[0] = (-Fz[0])%cm
                                    for kf in range(4): Gz[kf+1] = ((us*Gz[kf]) - Fz[kf+1])%cm
                                    jm = eval_full_companion_data(RXL, KL, Fz, Gz, Ddi, W_LEN, fixed_zb=3)
                                    od2 = ordx(jm["detD2"])
                                    if od2 is None or od2 + c_jet + 5 > W_LEN:
                                        ok_p = False; ext_w = max(ext_w + 140, (od2 or 250) + 40); need_s = max(need_s, (vd or 80) + c_jet + ext_w + 40); break
                                    f0, f1, f2, f3, zt = Gz; cm_c = RXL([KL(0)]*c_jet + [KL(1)])
                                    num_th_u = (((sj4*sj4 - f2*sj4 + f3*f1)%cm)*us)%cm
                                    g_rows.append([
                                        tj%cm_c, sj4%cm_c,
                                        div_series_exact(RXL, KL, jm["tr0"], jm["detD"], c_jet),
                                        div_series_exact(RXL, KL, jm["num_piH"], jm["detD2"], c_jet),
                                        div_series_exact(RXL, KL, (f3*f3)%cm, zt, c_jet),
                                        div_series_exact(RXL, KL, num_th_u, (zt*f0)%cm, c_jet),
                                    ])
                                if ok_p:
                                    gnames = ["t", "tau_R4", "H1+H2", "H1*H2", "f3^2/zt", "u*vartheta"]
                                    return brs, [[g_rows[ib][ig] for ib in range(len(brs))] for ig in range(len(gnames))], gnames
                        gain_fp, act_names = greedy_prefiltered_jet_gain(F2, mu, delta0, build_rinf_cluster)
                    elif is_P or is_Q:
                        cfg_tag = ("PQ_Regime_ii", "P=0" if is_P else "Q=0", f"mu={mu}")
                        fzb_box = [7 if beta.is_zero() else None]
                        def build_pq_cluster(c_jet):
                            need_s = max(90, 3*c_jet + 4*mu + 40); ext_w = max(60, 4*mu + 30)
                            while True:
                                E_sh, Nt_sh, Ns_sh, Eb_sh, brs = ensure_sh_branches(need_s)
                                ok_p = True; W_LEN = c_jet + ext_w; rows = []
                                for br in brs:
                                    FL = br["F"]; RXL, KL = FL.RX, FL.K
                                    s_full = RXL([KL(0)]*need_s + [KL(1)])
                                    den_s = (eval_on_br(Eb_sh, br, need_s) * eval_on_br([dt2], br, need_s)) % s_full
                                    vd = ordx(den_s)
                                    if vd is None or vd + W_LEN + 6 > need_s:
                                        ok_p = False; need_s = max(need_s + 160, (vd or 100) + W_LEN + 50); break
                                    tj = div_series_exact(RXL, KL, eval_on_br(Nt_sh, br, vd + W_LEN + 4), den_s, W_LEN + 2)
                                    sj = div_series_exact(RXL, KL, eval_on_br(Ns_sh, br, vd + W_LEN + 4), den_s, W_LEN + 2)
                                    cm2 = RXL([KL(0)]*(W_LEN + 2) + [KL(1)]); cm = RXL([KL(0)]*W_LEN + [KL(1)])
                                    us = RXL(br["u_s"].coeffs()[:W_LEN + 2]); ys = RXL(br["y_s"].coeffs()[:W_LEN + 2])
                                    Rs2 = (RXL([br["emb"](r0_2)]) + us) % cm2; bs2 = (RXL([br["emb"](beta)]) + ys) % cm2
                                    PQ2 = (Rs2*Rs2 + KL(6 if is_P else P - 6)*Rs2 + RXL([KL(25)])) % cm2
                                    wPQ = div_series_exact(RXL, KL, (bs2 - tj)%cm2 if is_P else tj, PQ2, W_LEN)
                                    tauPQ = div_series_exact(RXL, KL, sj, PQ2, W_LEN)
                                    try:
                                        cands, od2 = build_certified_cluster_cands(RXL, KL, Rs2%cm, bs2%cm, tj%cm, sj%cm, cm, fixed_zb=fzb_box[0], is_P=is_P, is_Q=is_Q, wPQ=wPQ, tauPQ=tauPQ)
                                    except ZeroDivisionError:
                                        assert fzb_box[0] is None
                                        fzb_box[0] = 7; ok_p = False; break
                                    if od2 is None or od2 + c_jet + 5 > W_LEN:
                                        ok_p = False; ext_w = max(ext_w + 150, (od2 or 280) + 50); need_s = max(need_s, (vd or 100) + c_jet + ext_w + 50); break
                                    cm_c = RXL([KL(0)]*c_jet + [KL(1)])
                                    rows.append((RXL, KL, [tj%cm_c, sj%cm_c, wPQ%cm_c, tauPQ%cm_c], cands))
                                if ok_p:
                                    nc = len(rows[0][3])
                                    valid = [ic for ic in range(nc) if all((ordx(r[3][ic][2]) is not None) and (ordx(r[3][ic][1]) is None or ordx(r[3][ic][1]) >= ordx(r[3][ic][2])) for r in rows)]
                                    base_gens = [[rows[ib][2][ig] for ib in range(len(brs))] for ig in range(4)]
                                    lazy_gens = base_gens + [lambda _ic=ic, _r=rows, _c=c_jet: [div_series_exact(r[0], r[1], r[3][_ic][1], r[3][_ic][2], _c) for r in _r] for ic in valid]
                                    gnames = ["t", "tau", "wPQ", "tauPQ"] + [rows[0][3][ic][0] for ic in valid]
                                    return brs, lazy_gens, gnames
                        gain_fp, act_names = greedy_prefiltered_jet_gain(F2, mu, delta0, build_pq_cluster)
                    else:
                        cfg_tag, has_inf_root = certify_fin_char0_config(F2, r0_2, beta)
                        fzb = 3 if has_inf_root else None
                        def build_fin_cluster(c_jet):
                            need_s = max(160, 3*c_jet + 130); ext_w = 130
                            while True:
                                E_sh, Nt_sh, Ns_sh, Eb_sh, brs = ensure_sh_branches(need_s)
                                ok_p = True; W_LEN = c_jet + ext_w; rows = []
                                for br in brs:
                                    FL = br["F"]; RXL, KL = FL.RX, FL.K
                                    s_full = RXL([KL(0)]*need_s + [KL(1)])
                                    den_s = (eval_on_br(Eb_sh, br, need_s) * eval_on_br([dt2], br, need_s)) % s_full
                                    vd = ordx(den_s)
                                    if vd is None or vd + W_LEN + 4 > need_s:
                                        ok_p = False; need_s = max(need_s + 140, (vd or 90) + W_LEN + 40); break
                                    tj = div_series_exact(RXL, KL, eval_on_br(Nt_sh, br, vd + W_LEN + 2), den_s, W_LEN)
                                    sj = div_series_exact(RXL, KL, eval_on_br(Ns_sh, br, vd + W_LEN + 2), den_s, W_LEN)
                                    cm = RXL([KL(0)]*W_LEN + [KL(1)])
                                    Rs = (RXL([br["emb"](r0_2)]) + RXL(br["u_s"].coeffs()[:W_LEN])) % cm
                                    bs = (RXL([br["emb"](beta)]) + RXL(br["y_s"].coeffs()[:W_LEN])) % cm
                                    cands, od2 = build_certified_cluster_cands(RXL, KL, Rs, bs, tj, sj, cm, fixed_zb=fzb)
                                    if od2 is None or od2 + c_jet + 5 > W_LEN:
                                        ok_p = False; ext_w = max(ext_w + 130, (od2 or 220) + 40); need_s = max(need_s, (vd or 90) + c_jet + ext_w + 40); break
                                    cm_c = RXL([KL(0)]*c_jet + [KL(1)])
                                    rows.append((RXL, KL, [tj%cm_c, sj%cm_c], cands))
                                if ok_p:
                                    nc = len(rows[0][3])
                                    valid = [ic for ic in range(nc) if all((ordx(r[3][ic][2]) is not None) and (ordx(r[3][ic][1]) is None or ordx(r[3][ic][1]) >= ordx(r[3][ic][2])) for r in rows)]
                                    base_gens = [[rows[ib][2][ig] for ib in range(len(brs))] for ig in range(2)]
                                    lazy_gens = base_gens + [lambda _ic=ic, _r=rows, _c=c_jet: [div_series_exact(r[0], r[1], r[3][_ic][1], r[3][_ic][2], _c) for r in _r] for ic in valid]
                                    gnames = ["t", "tau"] + [rows[0][3][ic][0] for ic in valid]
                                    return brs, lazy_gens, gnames
                        gain_fp, act_names = greedy_prefiltered_jet_gain(F2, mu, delta0, build_fin_cluster)

                    cluster_certified_centers.append({
                        "place": str(h)[:32], "type": "fin", "mu": mu, "gm": gm,
                        "orig": gm * delta0, "res": gain_fp, "rem": gm * delta0 - gain_fp,
                        "char0_surviving_config": list(cfg_tag), "active_generators": act_names,
                    })
                    print(f"  [{category_name} CLUSTER-FIN] {str(h)[:22]} (mu={mu},gm={gm}): {gain_fp}/{gm*delta0} cfg={cfg_tag} [{time.time()-t0:.1f}s]", flush=True)

                cat_res += gain_fp
                if gain_fp < gm * delta0:
                    unresolved.append({"place": str(h)[:32], "type": "fin", "mu": mu, "gm": gm, "orig": gm * delta0, "res": gain_fp, "rem": gm * delta0 - gain_fp})

        # --- 2. Center at b = inf ---
        if m_inf >= 2:
            E_inf = E_u[::-1]
            delta0_inf = compute_delta_at_center(F, E_inf, m_inf, min(raw_prec, max(24, m_disc // 2 + 16)))
            cat_orig += deg_P * delta0_inf
            if delta0_inf == 0:
                continue
            Nt_inf = [-Nt_u[268 - k] for k in range(N_B)]
            Ns_inf = [-Ns_u[268 - k] for k in range(N_B)]
            Ev_inf = [j * E_inf[j] for j in range(1, N_B + 1)]
            cached_inf = [None, 0]

            if in_R8:
                # Certified in verify_r8_binf_el.py + verify_r8_c_beta_unit.py: (b/t)/(R - r0)^2 in A_tilde_{Q_0}!
                r0p = (-F.K(h[1]) - r0_base)
                def Pval(x): return x*x + F.K(6)*x + F.K(25)
                def Ppval(x): return F.K(2)*x + F.K(6)
                assert not (r0p*Ppval(r0p)*Pval(r0_base) - r0_base*Ppval(r0_base)*Pval(r0p)).is_zero()
                def build_r8_inf(c_jet):
                    need_s = max(60, 3*c_jet + 40)
                    while True:
                        if cached_inf[0] is None or cached_inf[1] < need_s:
                            cached_inf[0] = extract_branches(E_inf, F, m_inf, need_s); cached_inf[1] = need_s
                        brs = cached_inf[0]; ok_p = True; ext_i = 20; g_l = []
                        for br in brs:
                            FL = br["F"]; RXL, KL = FL.RX, FL.K
                            s_full = RXL([KL(0)]*need_s + [KL(1)])
                            num_t = eval_on_br(Nt_inf, br, need_s)
                            den_b = (eval_on_br(Ev_inf, br, need_s) * eval_on_br([dt_u], br, need_s)) % s_full
                            # Note b/t = 1 / (t/b) = den_b / num_t! Divide den_b by (u_s^2 * num_t)!
                            us_f = RXL(br["u_s"].coeffs()[:need_s])
                            den_tot = (((us_f * us_f) % s_full) * num_t) % s_full
                            vd = ordx(den_tot)
                            if vd is None or vd + c_jet + ext_i > need_s:
                                ok_p = False; need_s = int(need_s * 1.8) + 80; break
                            g_l.append(div_series_exact(RXL, KL, den_b, den_tot, c_jet))
                        if ok_p:
                            return brs, [g_l], ["(b/t)/(R-r0)^2"]
                gain_inf, act_names = greedy_prefiltered_jet_gain(F, m_inf, delta0_inf, build_r8_inf)
                cluster_certified_centers.append({
                    "place": str(h)[:32], "type": "binf_R8", "mu": m_inf, "gm": deg_P,
                    "orig": deg_P * delta0_inf, "res": gain_inf, "rem": deg_P * delta0_inf - gain_inf,
                    "char0_surviving_config": ["Regime_B_L6_ord_bt_ge_2u"], "active_generators": act_names,
                })
                print(f"  [{category_name} R8-BINF] {str(h)[:22]}: {gain_inf}/{deg_P*delta0_inf} [{time.time()-t0:.1f}s]", flush=True)
            else:
                use_th25 = (not is_P) and (not is_Q) and (not is_R0) and (not is_Rinf) and (m_inf == 2) and certify_V_inf_at_binf(F, r0_base)
                skip_base_inf = (is_P or is_Q)  # PQ=0 b=inf (mu=26) goes directly to certified cluster pass!
                gain_inf = 0
                if not skip_base_inf:
                    def build_base_inf(c_jet):
                        need_s = max(40, 3*c_jet + 4*m_inf + 30)
                        while True:
                            if cached_inf[0] is None or cached_inf[1] < need_s:
                                cached_inf[0] = extract_branches(E_inf, F, m_inf, need_s); cached_inf[1] = need_s
                            brs = cached_inf[0]; ok_p = True; ext_inf = m_inf + 14
                            tb_l, sb_l, th25_l = [], [], []
                            for br in brs:
                                FL = br["F"]; RXL, KL = FL.RX, FL.K
                                s_full = RXL([KL(0)]*need_s + [KL(1)])
                                den_s = (eval_on_br(Ev_inf, br, need_s) * eval_on_br([dt_u], br, need_s)) % s_full
                                vd = ordx(den_s)
                                if vd is None or vd + c_jet + ext_inf + 4 > need_s:
                                    ok_p = False; need_s = int(need_s * 1.8) + 80; break
                                tb_j = div_series_exact(RXL, KL, eval_on_br(Nt_inf, br, vd + c_jet + ext_inf + 2), den_s, c_jet + ext_inf)
                                sb_j = div_series_exact(RXL, KL, eval_on_br(Ns_inf, br, vd + c_jet + ext_inf + 2), den_s, c_jet + ext_inf)
                                cm = RXL([KL(0)]*c_jet + [KL(1)])
                                tb_l.append(tb_j % cm); sb_l.append(sb_j % cm)
                                if use_th25:
                                    cm8 = RXL([KL(0)]*(c_jet + ext_inf) + [KL(1)])
                                    r0_s = (RXL([br["emb"](r0_base)]) + RXL(br["u_s"].coeffs()[:c_jet + ext_inf])) % cm8
                                    ys = RXL(br["y_s"].coeffs()[:c_jet + ext_inf])
                                    R2 = (r0_s*r0_s)%cm8; Pr = (R2 + KL(6)*r0_s + RXL([KL(25)]))%cm8; Qr = (R2 - KL(6)*r0_s + RXL([KL(25)]))%cm8
                                    Rm25 = (r0_s - RXL([KL(25)]))%cm8; Dd = (((Rm25*Pr)%cm8)*Qr)%cm8
                                    half_b = (((((r0_s*Pr)%cm8)*Qr)%cm8*ys)%cm8 - ((((r0_s*(KL(2)*r0_s+RXL([KL(6)])))%cm8)*Rm25)%cm8*Qr)%cm8 - (((KL(12)*r0_s*Rm25)%cm8)*(((R2-RXL([KL(25)]))*tb_j)%cm8)))%cm8
                                    bmt_b = (RXL([KL(1)]) - tb_j)%cm8
                                    Fz_b = [(KL(LZ_c[kf] if kf<len(LZ_c) else 0)*half_b + ((Dd*((KL(TB_c[kf] if kf<len(TB_c) else 0)*bmt_b + KL(TT_c[kf] if kf<len(TT_c) else 0)*tb_j + KL(MZ_c[kf] if kf<len(MZ_c) else 0)*ys)%cm8))%cm8))%cm8 for kf in range(6)]
                                    Gz_b = [None]*5; rg = Fz_b[5]; Gz_b[4] = rg
                                    for kf in range(4, 0, -1): rg = (Fz_b[kf] + ((rg*r0_s)%cm8))%cm8; Gz_b[kf-1] = rg
                                    f0, f1, f2, f3, zt = Gz_b
                                    g0 = (f0 + KL(25)*f1 + KL(625)*f2 + KL(15625)*f3 + KL(390625)*zt)%cm8
                                    g1 = (f1 + KL(50)*f2 + KL(1875)*f3 + KL(62500)*zt)%cm8
                                    g2 = (f2 + KL(75)*f3 + KL(3750)*zt)%cm8; g3 = (f3 + KL(100)*zt)%cm8
                                    tau25_b = (sb_j + KL(25)*f3 + KL(1250)*zt)%cm8
                                    den25 = (zt*g0)%cm8; vd25 = ordx(den25)
                                    if vd25 is None or vd25 > ext_inf:
                                        ok_p = False; need_s = int(need_s * 1.8) + 80; break
                                    th25_l.append(div_series_exact(RXL, KL, (tau25_b*tau25_b - g2*tau25_b + g3*g1)%cm8, den25, c_jet))
                            if ok_p:
                                gout = [tb_l, sb_l] + ([th25_l] if use_th25 else [])
                                return brs, gout
                    gain_inf = exact_center_jet_gain(F, None, m_inf, delta0_inf, build_base_inf)

                if gain_inf < deg_P * delta0_inf:
                    if is_P or is_Q:
                        cfg_tag_i = [("PQ_binf_u0_eq_1", "P=0" if is_P else "Q=0")]
                        fzb_i_box = [None]
                    else:
                        surv_i, has_inf_i = certify_binf_char0_config(F, r0_base, is_Rpm5=is_Rpm5)
                        cfg_tag_i = [list(c) for c in surv_i]
                        fzb_i_box = [3 if has_inf_i else None]

                    def build_inf_cluster(c_jet):
                        need_s = max(180 if not (is_P or is_Q) else 260, 3*c_jet + 150); ext_w = 140 if not (is_P or is_Q) else 180
                        while True:
                            if cached_inf[0] is None or cached_inf[1] < need_s:
                                cached_inf[0] = extract_branches(E_inf, F, m_inf, need_s); cached_inf[1] = need_s
                            brs = cached_inf[0]; ok_p = True; W_LEN = c_jet + ext_w; rows = []
                            for br in brs:
                                FL = br["F"]; RXL, KL = FL.RX, FL.K
                                s_full = RXL([KL(0)]*need_s + [KL(1)])
                                den_s = (eval_on_br(Ev_inf, br, need_s) * eval_on_br([dt_u], br, need_s)) % s_full
                                vd = ordx(den_s)
                                if vd is None or vd + W_LEN + 6 > need_s:
                                    ok_p = False; need_s = max(need_s + 150, (vd or 100) + W_LEN + 50); break
                                tb_j = div_series_exact(RXL, KL, eval_on_br(Nt_inf, br, vd + W_LEN + 4), den_s, W_LEN + 2)
                                sb_j = div_series_exact(RXL, KL, eval_on_br(Ns_inf, br, vd + W_LEN + 4), den_s, W_LEN + 2)
                                cm2 = RXL([KL(0)]*(W_LEN + 2) + [KL(1)]); cm = RXL([KL(0)]*W_LEN + [KL(1)])
                                us = RXL(br["u_s"].coeffs()[:W_LEN + 2]); ys = RXL(br["y_s"].coeffs()[:W_LEN])
                                Rs2 = (RXL([br["emb"](r0_base)]) + us) % cm2
                                try:
                                    if is_P or is_Q:
                                        PQ2 = (Rs2*Rs2 + KL(6 if is_P else P - 6)*Rs2 + RXL([KL(25)])) % cm2
                                        wPQ = div_series_exact(RXL, KL, (RXL([KL(1)]) - tb_j)%cm2 if is_P else tb_j, PQ2, W_LEN)
                                        tauPQ = div_series_exact(RXL, KL, sb_j, PQ2, W_LEN)
                                        cands, od2 = build_certified_cluster_cands(RXL, KL, Rs2%cm, None, tb_j%cm, sb_j%cm, cm, fixed_zb=fzb_i_box[0], is_P=is_P, is_Q=is_Q, wPQ=wPQ, tauPQ=tauPQ, is_inf=True, ys=ys)
                                        base_r = [(tb_j%(RXL([KL(0)]*c_jet+[KL(1)]))), (sb_j%(RXL([KL(0)]*c_jet+[KL(1)]))), (wPQ%(RXL([KL(0)]*c_jet+[KL(1)]))), (tauPQ%(RXL([KL(0)]*c_jet+[KL(1)])))]
                                    else:
                                        cands, od2 = build_certified_cluster_cands(RXL, KL, Rs2%cm, None, tb_j%cm, sb_j%cm, cm, fixed_zb=fzb_i_box[0], is_inf=True, ys=ys)
                                        base_r = [(tb_j%(RXL([KL(0)]*c_jet+[KL(1)]))), (sb_j%(RXL([KL(0)]*c_jet+[KL(1)])))]
                                except ZeroDivisionError:
                                    assert fzb_i_box[0] is None
                                    fzb_i_box[0] = 7; ok_p = False; break
                                if od2 is None or od2 + c_jet + 5 > W_LEN:
                                    ok_p = False; ext_w = max(ext_w + 140, (od2 or 240) + 50); need_s = max(need_s, (vd or 90) + c_jet + ext_w + 50); break
                                rows.append((RXL, KL, base_r, cands))
                            if ok_p:
                                nc = len(rows[0][3])
                                valid = [ic for ic in range(nc) if all((ordx(r[3][ic][2]) is not None) and (ordx(r[3][ic][1]) is None or ordx(r[3][ic][1]) >= ordx(r[3][ic][2])) for r in rows)]
                                bnames = ["tb", "sb", "wPQ_inf", "tauPQ_inf"] if (is_P or is_Q) else ["tb", "sb"]
                                base_gens = [[rows[ib][2][ig] for ib in range(len(brs))] for ig in range(len(bnames))]
                                lazy_gens = base_gens + [lambda _ic=ic, _r=rows, _c=c_jet: [div_series_exact(r[0], r[1], r[3][_ic][1], r[3][_ic][2], _c) for r in _r] for ic in valid]
                                gnames = bnames + [rows[0][3][ic][0] for ic in valid]
                                return brs, lazy_gens, gnames

                    gain_inf, act_names = greedy_prefiltered_jet_gain(F, m_inf, delta0_inf, build_inf_cluster)
                    cluster_certified_centers.append({
                        "place": str(h)[:32], "type": "binf", "mu": m_inf, "gm": deg_P,
                        "orig": deg_P * delta0_inf, "res": gain_inf, "rem": deg_P * delta0_inf - gain_inf,
                        "char0_surviving_config": cfg_tag_i, "active_generators": act_names,
                    })
                    print(f"  [{category_name} CLUSTER-BINF] {str(h)[:22]} (mu={m_inf},gm={deg_P}): {gain_inf}/{deg_P*delta0_inf} [{time.time()-t0:.1f}s]", flush=True)

            cat_res += gain_inf
            if gain_inf < deg_P * delta0_inf:
                unresolved.append({"place": str(h)[:32], "type": "binf", "mu": m_inf, "gm": deg_P, "orig": deg_P * delta0_inf, "res": gain_inf, "rem": deg_P * delta0_inf - gain_inf})

    print(f"=== {category_name}: orig={cat_orig}, res={cat_res}, rem={cat_orig - cat_res} [{time.time()-t0:.2f}s] ===", flush=True)
    return {
        "orig": cat_orig, "res": cat_res, "rem": cat_orig - cat_res,
        "n_cluster_centers_certified": len(cluster_certified_centers),
        "cluster_certified_centers": cluster_certified_centers,
        "unresolved": unresolved,
    }


def main():
    t0 = time.time()
    places = json.loads((AG_OUT / "places.json").read_text())
    pq_places = [pl for pl in places if pl["m"] == 2548]
    rinf_places = [{"m": 138, "deg": 1, "h": None, "at_lc": 0}]
    p122_places = [pl for pl in places if pl["m"] not in (6, 2548, 76462)]
    assert len(pq_places) == 2 and len(p122_places) == 122

    res_pq = process_place_list_v4(pq_places, "PQ = 0", t0)
    res_rinf = process_place_list_v4(rinf_places, "R = inf", t0)
    res_p122 = process_place_list_v4(p122_places, "Other 122 special places", t0)

    assert res_pq["orig"] == 4856 and res_rinf["orig"] == 69 and res_p122["orig"] == 5014
    tot_rem = res_pq["rem"] + res_rinf["rem"] + res_p122["rem"]
    assert tot_rem == 0, f"Expected 0 remaining across all 125 places, got {tot_rem}!"

    out_cert = {
        "PQ_roots": res_pq,
        "R_eq_inf": res_rinf,
        "other_122_special_places": res_p122,
        "total_orig_125_places": 4856 + 69 + 5014,
        "total_resolved_125_places": res_pq["res"] + res_rinf["res"] + res_p122["res"],
        "total_remaining_125_places": tot_rem,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    out_path = SCRATCH / "all_remaining_jet_v4_cert.json"
    out_path.write_text(json.dumps(out_cert, indent=2) + "\n")
    print(f"\n[DONE] ALL 125 PLACES V4 CERTIFICATE WRITTEN TO {out_path}: 9939 / 9939 RESOLVED, REMAINING = 0 ({time.time()-t0:.2f}s)!!", flush=True)

if __name__ == "__main__":
    main()
