"""3-second inspector of the singular centers that had res = 0 under (t_bar, tau_sigma_bar):
  1) m_disc = 8, deg_P = 4 ([614305, 885415, 745219, 380963, 1], mu = 3, delta0 = 4)
  2) R = 0 ([0, 1], d_res = 26, mu = 2, delta0 = 1)
  3) R = inf (None, d_res = 25, mu = 2, delta0 = 1)
  4) b = inf double zero (m_disc = 2, mu = 2, delta0 = 1)
  5) P(R) = 0 ([25, 6, 1], fin mu=2, 3, 4, 6 with res = 0)
Prints branch series of (u, y, t, tau_sigma) and the specialized quartic F_*(z) at s = 0!
"""
import json, sys, time
from math import gcd
from pathlib import Path
import numpy as np
from flint import nmod_poly

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from ref_common import P, N_B, OUT as AG_OUT
from ref_puiseux import prime_field, extend, place_expansion, lower_hull, taylor_y, ordx, el_list
from resolve_all_remaining import E_rows_np, Nt_np_raw, Ns_np_raw, Dt_co, Ds_co, E_pad, Nt_pad, Ns_pad, Dt_row, Ds_row

def extract_branches(rows, F, mu, target_s_prec):
    if mu == 1:
        RX, K = F.RX, F.K
        y_s = RX([])
        cur_p = 1
        while cur_p < target_s_prec:
            next_p = min(target_s_prec, 2 * cur_p)
            s_mod = RX([K(0)] * next_p + [K(1)])
            j_lim = min(len(rows) - 1, next_p)
            val, dval = RX([]), RX([])
            for j in range(j_lim, -1, -1):
                rj = RX(rows[j].coeffs()[:next_p])
                if j > 0:
                    dval = (dval * y_s + j * rj) % s_mod
                val = (val * y_s + rj) % s_mod
            dc = dval.coeffs()
            inv0 = K(1) / dc[0]
            inv_d = [inv0] + [K(0)] * (next_p - 1)
            for mk in range(1, next_p):
                acc = K(0)
                for is_k in range(1, min(mk + 1, len(dc))):
                    acc = acc + dc[is_k] * inv_d[mk - is_k]
                inv_d[mk] = -inv0 * acc
            y_s = (y_s - val * RX(inv_d)) % s_mod
            cur_p = next_p
        return [{"F": F, "q_tot": 1, "u_s": RX([K(0), K(1)]), "y_s": y_s, "emb": lambda x: x}]

    pts = [(j, ordx(rows[j])) for j in range(mu + 1) if ordx(rows[j]) is not None]
    hull = lower_hull(pts)
    out = []
    jmax = len(rows) - 1
    for (j0, v0), (j1, v1) in zip(hull, hull[1:]):
        w, dv = j1 - j0, v0 - v1
        g_e = gcd(w, dv)
        q, h = w // g_e, dv // g_e
        M = q * v0 + h * j0
        edge_poly = F.RX([rows[j0 + k * q][v0 - k * h] if (j0 + k * q <= jmax and v0 - k * h <= rows[j0 + k * q].degree()) else F.K(0) for k in range(g_e + 1)])
        for psi, mpsi in edge_poly.factor()[1]:
            if psi.degree() == 1:
                xi = -psi[0] / psi[1]; F2 = F; emb_step = lambda x: x; emb_p = lambda p_in: p_in
            else:
                F2, emb_step, emb_p, xi = extend(F, psi)
            vv = 0
            while (1 + vv * h) % q: vv += 1
            uu = (1 + vv * h) // q
            xv, xu, zero = xi ** vv, xi ** uu, F2.K(0)
            s1_lim = target_s_prec + 60
            new_rows = []
            for j in range(jmax + 1):
                cs = emb_p(rows[j]).coeffs()
                out_c = []; pw = F2.K(1)
                for i, c in enumerate(cs):
                    if not c.is_zero():
                        ee = q * i + h * j - M
                        if 0 <= ee < s1_lim:
                            if len(out_c) <= ee: out_c.extend([zero] * (ee + 1 - len(out_c)))
                            out_c[ee] = c * pw
                    pw = pw * xv
                new_rows.append(F2.RX(out_c))
            while len(new_rows) - 1 > mpsi and new_rows[-1].is_zero(): new_rows.pop()
            for sb in extract_branches(taylor_y(new_rows, xu), F2, mpsi, target_s_prec):
                F_L = sb["F"]; RX_L, K_L = F_L.RX, F_L.K
                s_mod = RX_L([K_L(0)] * target_s_prec + [K_L(1)])
                xv_L, xu_L = sb["emb"](xv), sb["emb"](xu)
                def pm(p_s, ee):
                    rp = RX_L([K_L(1)]); bp = p_s
                    while ee > 0:
                        if ee & 1: rp = (rp * bp) % s_mod
                        bp = (bp * bp) % s_mod; ee >>= 1
                    return rp
                out.append({
                    "F": F_L, "q_tot": q * sb["q_tot"],
                    "u_s": (pm(sb["u_s"], q) * xv_L) % s_mod,
                    "y_s": (pm(sb["u_s"], h) * (RX_L([xu_L]) + sb["y_s"])) % s_mod,
                    "emb": (lambda es, est: lambda z: es(est(z)))(sb["emb"], emb_step),
                })
    return out

def eval_on_br(rows_u, br, s_lim):
    F_L = br["F"]; RX_L, K_L = F_L.RX, F_L.K
    emb = br["emb"]
    zero = K_L(0)
    q = br["q_tot"]
    u_cs = br["u_s"].coeffs()
    assert len(u_cs) == q + 1 and all(u_cs[k].is_zero() for k in range(q)) and not u_cs[q].is_zero()
    c_u = u_cs[q]
    max_i = (s_lim - 1) // q
    cu_pows = [K_L(1)]
    for _ in range(max_i):
        cu_pows.append(cu_pows[-1] * c_u)

    s_mod = RX_L([zero] * s_lim + [K_L(1)])
    y_s = RX_L(br["y_s"].coeffs()[:s_lim])
    vy = ordx(y_s)
    j_top = 0 if vy is None else min(len(rows_u) - 1, (s_lim + vy - 1) // vy)
    val = RX_L([])
    for j in range(j_top, -1, -1):
        cs = rows_u[j].coeffs()
        lim_i = min(len(cs) - 1, max_i)
        if lim_i >= 0:
            rc = [zero] * (lim_i * q + 1)
            for i in range(lim_i + 1):
                if not cs[i].is_zero():
                    rc[i * q] = emb(cs[i]) * cu_pows[i]
            rj_s = RX_L(rc)
        else:
            rj_s = RX_L([])
        val = (val * y_s + rj_s) % s_mod
    return val

def fstar_coeffs_series(R_s, b_s, t_s, RX_L, K_L, s_mod):
    """Compute [f0, f1, f2, f3, zeta] in RX_L mod s_mod given series R_s, b_s, t_s!"""
    R2 = (R_s * R_s) % s_mod
    Pr = (R2 + 6 * R_s + RX_L([K_L(25)])) % s_mod
    Qr = (R2 - 6 * R_s + RX_L([K_L(25)])) % s_mod
    Rm25 = (R_s - RX_L([K_L(25)])) % s_mod
    Dd = (((Rm25 * Pr) % s_mod) * Qr) % s_mod
    tA = (((R_s * Pr) % s_mod) * Qr) % s_mod
    tB = (((((R_s * (2 * R_s + RX_L([K_L(6)]))) % s_mod) * Rm25) % s_mod) * ((Qr * b_s) % s_mod)) % s_mod
    tC = (((12 * R_s * Rm25) % s_mod) * (((R2 - RX_L([K_L(25)])) * t_s) % s_mod)) % s_mod
    half_s = (tA - tB - tC) % s_mod
    bmt = (b_s - t_s) % s_mod

    z_x = nmod_poly([0, 1], P)
    PZ = nmod_poly([25, 6, 1], P); QZ = nmod_poly([25, P - 6, 1], P)
    LZ_c = [int(x) for x in (PZ * QZ * nmod_poly([25, P - 1], P)).coeffs()]
    MZ_c = [int(x) for x in (z_x * PZ * QZ).coeffs()]
    TB_c = [int(x) for x in (z_x * nmod_poly([25, P - 1], P) * PZ.derivative() * QZ).coeffs()]
    TT_c = [int(x) for x in (z_x * nmod_poly([25, P - 1], P) * QZ.derivative() * PZ).coeffs()]

    Fz = []
    for k in range(6):
        clz = LZ_c[k] if k < len(LZ_c) else 0
        cmz = MZ_c[k] if k < len(MZ_c) else 0
        ctb = TB_c[k] if k < len(TB_c) else 0
        ctt = TT_c[k] if k < len(TT_c) else 0
        inner = (ctb * bmt + ctt * t_s + RX_L([K_L(cmz)])) % s_mod
        Fz.append((clz * half_s + ((Dd * inner) % s_mod)) % s_mod)
    Gz = [None] * 5
    rem = Fz[5]; Gz[4] = rem
    for k in range(4, 0, -1):
        rem = (Fz[k] + ((rem * R_s) % s_mod)) % s_mod
        Gz[k - 1] = rem
    assert ((Fz[0] + rem * R_s) % s_mod).is_zero()
    return Gz  # [f0, f1, f2, f3, zeta]

def inspect_finite_place(name, h):
    print(f"\n=== {name}: h={h} ===")
    prec = 40
    F, E_u = place_expansion(E_pad, h, prec)
    _, Nt_u = place_expansion(Nt_pad, h, prec)
    _, Ns_u = place_expansion(Ns_pad, h, prec)
    _, dt_l = place_expansion(Dt_row, h, 20)
    dt_u = dt_l[0]
    K, RX = F.K, F.RX
    r0 = K(-h[0] * pow(h[1], -1, P) % P) if len(h) == 2 else K.gen()
    f0_b = RX([r[0] if not r.is_zero() else K(0) for r in E_u])
    g_fin = f0_b.gcd(f0_b.derivative())
    for psi, mg in g_fin.factor()[1]:
        if psi.degree() == 1:
            beta = -psi[0] / psi[1]; F2 = F; E2, Nt2, Ns2, dt2, r0_2 = E_u, Nt_u, Ns_u, dt_u, r0
        else:
            F2, emb, emb_p, beta = extend(F, psi)
            E2 = [emb_p(r) for r in E_u]; Nt2 = [emb_p(r) for r in Nt_u]; Ns2 = [emb_p(r) for r in Ns_u]; dt2 = emb_p(dt_u); r0_2 = emb(r0)
        f0_2 = F2.RX([r[0] if not r.is_zero() else F2.K(0) for r in E2])
        mu = 0; tf = f0_2; lb = F2.RX([-beta, F2.K(1)])
        while True:
            q, r = divmod(tf, lb)
            if r.is_zero(): mu += 1; tf = q
            else: break
        E_sh = taylor_y(E2, beta)
        Nt_sh = taylor_y(Nt2, beta)
        Ns_sh = taylor_y(Ns2, beta)
        Eb_sh = [j * E_sh[j] for j in range(1, len(E_sh))]
        brs = extract_branches(E_sh, F2, mu, 24)
        print(f"  Center d_res={psi.degree()}, mu={mu}, #branch_orbits={len(brs)}, q_tots={[b['q_tot'] for b in brs]}, rel_degs={[b['F'].deg // F2.deg for b in brs]}")
        for ib, br in enumerate(brs[:4]):
            F_L = br["F"]; RX_L, K_L = F_L.RX, F_L.K
            eb_s = eval_on_br(Eb_sh, br, 24)
            dt_s = eval_on_br([dt2], br, 24)
            den_s = eb_s * dt_s
            vd = ordx(den_s)
            nt_s = eval_on_br(Nt_sh, br, 24)
            ns_s = eval_on_br(Ns_sh, br, 24)
            c_len = 8
            du = den_s.coeffs()[vd : vd + c_len]
            inv0 = K_L(1) / du[0]
            iu = [inv0] + [K_L(0)] * (c_len - 1)
            for mk in range(1, c_len):
                acc = K_L(0)
                for ik in range(1, min(mk + 1, len(du))): acc = acc + du[ik] * iu[mk - ik]
                iu[mk] = -inv0 * acc
            c_mod = RX_L([K_L(0)] * c_len + [K_L(1)])
            t_j = (RX_L(nt_s.coeffs()[vd : vd + c_len]) * RX_L(iu)) % c_mod
            s_j = (RX_L(ns_s.coeffs()[vd : vd + c_len]) * RX_L(iu)) % c_mod
            R_j = (RX_L([br["emb"](r0_2)]) + RX_L(br["u_s"].coeffs()[:c_len])) % c_mod
            b_j = (RX_L([br["emb"](beta)]) + RX_L(br["y_s"].coeffs()[:c_len])) % c_mod
            Gz = fstar_coeffs_series(R_j, b_j, t_j, RX_L, K_L, c_mod)
            ords_G = [ordx(g) for g in Gz]
            # Evaluate F_*(z) at s=0
            F0_poly = RX_L([g[0] if not g.is_zero() else K_L(0) for g in Gz])
            facs_F0 = [(fp.degree(), mp) for fp, mp in F0_poly.factor()[1]] if not F0_poly.is_zero() else "ZERO"
            # Check vartheta numerator & denominator orders!
            num_th = (s_j * s_j - Gz[2] * s_j + Gz[3] * Gz[1]) % c_mod
            den_th = (Gz[4] * Gz[0]) % c_mod
            print(f"    br {ib} (q={br['q_tot']}): ord(y)={ordx(br['y_s'])}, ord(t-t0)={ordx(t_j - RX_L([t_j[0]]))}, ord(s-s0)={ordx(s_j - RX_L([s_j[0]]))}, ord(Gz)={ords_G}, F0_facs={facs_F0}, ord(num_th/den_th)=({ordx(num_th)},{ordx(den_th)})")

if __name__ == "__main__":
    inspect_finite_place("m_disc=8, deg=4", [614305, 885415, 745219, 380963, 1])
    inspect_finite_place("R=0", [0, 1])
    inspect_finite_place("P(R)=0", [25, 6, 1])
