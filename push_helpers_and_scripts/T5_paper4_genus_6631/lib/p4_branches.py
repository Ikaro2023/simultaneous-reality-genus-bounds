"""Branch (Duval-Puiseux) extraction and evaluation, copied verbatim from the read-only
release script genus_6631/scripts/inspect_zero_res_centers.py (functions extract_branches,
eval_on_br), Apache-2.0."""
import sys
sys.dont_write_bytecode = True
from math import gcd
from p4_puiseux import extend, lower_hull, taylor_y, ordx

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

