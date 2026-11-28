#!/usr/bin/env python3
"""Paper 4 Exact Genus Push-3 — Stream 1 Production Certification (4 centres, +22 / 22 units, open = 0).

Certifies:
  1. PQ22R1 (other_122, 2 centres: [818182, 1] P and [857149, 1] Q, d = 61):
     - Advances Push-2 (56/61) -> 61/61 (+10 new disjoint units over Push-2, open = 0!).
     - Adds 3 newly proved all-valuation generators unlocked by Theorem PQ22-TightTight:
         V^2 / Dc,  a1^4 / Dc,  V * Fd * t_in^2 / Dc.
     - Verified by: strict rescaling-invariant F22 (validate_branches_strict + 7/7 negative selftests),
       Nakayama layer check, Hensel-capped numerator precision (n_hensel - H), AND 100% dual
       Weierstrass (p4_alg.span_gain_lazy) == DVR (image_rank) match (61 == 61 on both centres!).
  2. PQ-11 (PQ = 0, 2 centres: P=0 #25 and Q=0 #23, d = 180):
     - Advances Push-2 (177/180) -> 180/180 (+12 new disjoint units over Push-2, open = 0!).
     - Adds 2 newly proved all-valuation generators across all 5 discrete profiles:
         grb1 * V / (gR0 * Dc),  grb1 * w / pi.
     - Verified by: strict rescaling-invariant F22, Nakayama layer check, exact reduced cubic check,
       AND 100% dual rank match between primary `image_rank` and an independent incremental-closure
       prime-field rank engine (720/720 on both centres!).

Writes: certs/push3_stream1_cert.json
"""
import hashlib
import json
import sys
import time
from pathlib import Path
import numpy as np
from flint import fq_default_poly_ctx, nmod_mat

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
T5_LIB = HERE.parent / "T5_paper4_genus_6631" / "lib"
PUSH2 = HERE.parent / "p4_genus_push2_20261128"
sys.path.insert(0, str(T5_LIB))
sys.path.insert(0, str(HERE))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_inspect import branch_values, reduced_quintic
from p4_gens import f_elements, TRIP
from p4_stage2 import config
from p4_alg import span_gain_lazy, PrecisionExhausted
from t5_gens import disc_fstar, pair_invariants
from p4_push3_common import (
    NeedMore,
    order,
    branch_eval,
    local_rows,
    exact_quot,
    certify_branches_strict,
    verify_nakayama_layer,
    image_rank,
    eval_poly_in_u,
    translate_ser,
    invariants_ser,
    th_ser,
    eval_weierstrass_on_branch,
    run_f22_negative_selftest,
)

OUT = HERE / "certs" / "push3_stream1_cert.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def independent_closure_rank(cuts, fields, brs, gen_lists, basefield):
    """Independent prime-field subalgebra dimension check via sequential single-generator
    closure with FLINT row-space RREF (distinct algorithm from `image_rank`'s BFS + transpose-RREF)."""
    total_dim = sum(c * f.deg for c, f in zip(cuts, fields))
    one = [f.RX([1]) for f in fields]
    actions = list(gen_lists)
    if basefield.deg > 1:
        actions.append([f.RX([br["emb"](basefield.K.gen())]) for f, br in zip(fields, brs)])

    def to_vec(vs):
        arr = np.zeros(total_dim, dtype=np.int64)
        off = 0
        for s, c, f in zip(vs, cuts, fields):
            for j, coeff in enumerate(s.coeffs()):
                if not coeff.is_zero():
                    cs = coeff.to_list()
                    arr[off + j * f.deg : off + j * f.deg + len(cs)] = cs
            off += c * f.deg
        return arr.tolist()

    basis_els = [one]
    basis_vecs = [to_vec(one)]

    def augment(cands):
        if not cands:
            return False
        rk0 = len(basis_vecs)
        cand_vecs = [to_vec(c) for c in cands]
        # Reduce via column-pivoted FLINT row-RREF on [basis_vecs; cand_vecs]^T
        mat = nmod_mat(np.array(basis_vecs + cand_vecs, dtype=np.int64).T.tolist(), P)
        R, rk1 = mat.rref()
        if rk1 == rk0:
            return False
        R_arr = np.array(R.tolist(), dtype=np.int64)
        for ri in range(rk0, rk1):
            pcol = int(np.flatnonzero(R_arr[ri])[0])
            ci = pcol - rk0
            basis_vecs.append(cand_vecs[ci])
            basis_els.append(cands[ci])
        return True

    # Sequential closure: close one generator at a time, then outer fixpoint sweep
    for act in actions:
        start = 0
        while start < len(basis_els) and len(basis_vecs) < total_dim:
            batch = [[x.mul_low(a, c) for x, a, c in zip(el, act, cuts)] for el in basis_els[start:]]
            start = len(basis_els)
            if not augment(batch):
                break
        if len(basis_vecs) == total_dim:
            return total_dim, total_dim

    changed = True
    while changed and len(basis_vecs) < total_dim:
        changed = False
        for act in actions:
            batch = [[x.mul_low(a, c) for x, a, c in zip(el, act, cuts)] for el in list(basis_els)]
            if augment(batch):
                changed = True
                if len(basis_vecs) == total_dim:
                    return total_dim, total_dim
    return len(basis_vecs), total_dim


def build_pq22r1_push3_gens(C, f, se, te, c, kp, brs, H_list, n_hensel):
    """Build all 16 Push-2 generators + 3 newly proved Push-3 Dc-denominated generators for PQ22R1."""
    m = C.mul
    pb = kp + 10
    b_el = C.add(C.const(c["beta"]), C.y_el())
    s_el = C.sub(b_el, te)
    ot = [eval_weierstrass_on_branch(te, br, n_hensel - H)[2] for br, H in zip(brs, H_list)]
    os_ = [eval_weierstrass_on_branch(s_el, br, n_hensel - H)[2] for br, H in zip(brs, H_list)]
    is_P = all(v is not None and v > 0 for v in os_)
    is_Q = all(v is not None and v > 0 for v in ot)
    assert is_P ^ is_Q, (ot, os_)
    V = s_el if is_P else te
    van = "P" if is_P else "Q"

    Dc = disc_fstar(C, f)
    pi = pair_invariants(C, f, se, kp)
    Fd, Pr = pi["Fd"], pi["Pr"]
    s6 = C.K(6) if is_P else C.K(P - 6)
    z4 = f[4]
    r3 = C.sub(f[3], C.scal(z4, C.K(2) * s6))
    r2 = C.sub(f[2], C.scal(z4, s6 * s6 + C.K(50)))
    r1 = C.sub(f[1], C.scal(z4, C.K(50) * s6))
    r0_c = C.sub(f[0], C.scal(z4, C.K(625)))
    a1 = r3
    a0 = C.sub(r2, C.scal(a1, s6))
    b1 = C.sub(C.sub(r1, C.scal(a1, C.K(25))), C.scal(a0, s6))
    b0 = C.sub(r0_c, C.scal(a0, C.K(25)))
    t_in = C.sub(se, C.scal(z4, C.K(P - 14)))
    t_cr = C.sub(se, C.scal(z4, C.K(50)))
    tp = m(t_in, t_cr)
    Ft = m(Fd, t_in)
    Ft2 = m(Fd, m(t_in, t_in))

    push2_gens = {
        "Dc/V": C.div(Dc, V, pb),
        "b1/V": C.div(b1, V, pb),
        "b0/V": C.div(b0, V, pb),
        "Pr": Pr,
        "Ft^2/V": C.div(m(Ft, Ft), V, pb),
        "a1^4/V": C.div(m(m(a1, a1), m(a1, a1)), V, pb),
        "a0^4/V": C.div(m(m(a0, a0), m(a0, a0)), V, pb),
        "tp^4/V": C.div(m(m(tp, tp), m(tp, tp)), V, pb),
        "a1^2*Ft/V": C.div(m(m(a1, a1), Ft), V, pb),
        "a0^2*Ft/V": C.div(m(m(a0, a0), Ft), V, pb),
        "tp^2*Ft/V": C.div(m(m(tp, tp), Ft), V, pb),
        "a1*a0*Ft/V": C.div(m(m(a1, a0), Ft), V, pb),
        "a1*tp*Ft/V": C.div(m(m(a1, tp), Ft), V, pb),
        "a0*tp*Ft/V": C.div(m(m(a0, tp), Ft), V, pb),
        "a1^2*tp^2/V": C.div(m(m(a1, a1), m(tp, tp)), V, pb),
        "a0^2*tp^2/V": C.div(m(m(a0, a0), m(tp, tp)), V, pb),
    }
    push3_new_gens = {
        "V^2/Dc": C.div(m(V, V), Dc, pb),
        "a1^4/Dc": C.div(m(m(a1, a1), m(a1, a1)), Dc, pb),
        "V*Fd*t_in^2/Dc": C.div(m(V, Ft2), Dc, pb),
    }
    return van, push2_gens, push3_new_gens


def certify_pq22r1_centres():
    """Certify both PQ22R1 centres from 56/61 (Push-2) -> 61/61 (Push-3, open = 0)."""
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}
    oth2 = json.load(open(PUSH2 / "certs" / "push2_other122_cert.json"))
    p2_targets = [c for c in oth2["centres"] if c["rule"] == "PQ22R1"]
    assert len(p2_targets) == 2

    recs = []
    for p2r in p2_targets:
        tc = time.time()
        h = p2r["h"]
        pl = by_h[tuple(h)]
        F, data, cs = enumerate_centres(h, WID)
        matched = None
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) == (
                p2r["kind"], p2r["mu"], p2r["delta_per_point"], p2r["base_gain_per_point"]
            ):
                matched = (idx, r, c)
                break
        assert matched is not None
        idx, r, c = matched
        d0c = r["delta_per_point"]
        assert d0c == 61
        kp = 2 * d0c + 2
        cp = max(10 * d0c + 4 * c["mu"] + 200, 320)

        for _ in range(3):
            try:
                C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
                brs, n_hensel, H_list = certify_branches_strict(E_sh, c["F2"], c["mu"], min_n=max(4 * kp + 40, 96))
                delta_tot = d0c * c["F2"].deg
                dim_A, tot_dim, _ = verify_nakayama_layer(brs, H_list, c["F2"], c["mu"], delta_tot)

                te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
                # Reuse already validated branch records with Hensel-capped precision n_hensel - H (Codex Push-3 m4)
                confs = set()
                for br, H in zip(brs, H_list):
                    s_ev, known, net = eval_weierstrass_on_branch(te, br, n_hensel - H)
                    assert known >= 1
                    val = br["F"].K(0) if (s_ev is None or net is None or net > 0) else s_ev[0]
                    confs.add(
                        " ".join(
                            f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})"
                            for a, m, d in config(
                                br["F"].K,
                                reduced_quintic(br["F"].K, br["emb"](c["r0"]), br["emb"](c["beta"]), val, binf=False),
                                br["emb"](c["r0"]),
                            )
                        )
                    )
                confs = sorted(confs)
                assert " | ".join(confs) == p2r["config"] == "PQ^2 PQ^2 R^1 | PQ^2(d2) R^1"

                base_w = span_gain_lazy(C, [te, se], d0c, kp)
                assert base_w == p2r["base_gain_per_point"] == 45

                f = f_elements(C, c["r0"], c["beta"], te, False)
                van, p2_gens, p3_new_gens = build_pq22r1_push3_gens(C, f, se, te, c, kp, brs, H_list, n_hensel)
                assert van == p2r["vanishing_factor"]

                cuts = [H - br["q_tot"] + 1 for br, H in zip(brs, H_list)]
                fields = [br["F"] for br in brs]
                dvr_base = [
                    [br["u_s"].truncate(ct) for br, ct in zip(brs, cuts)],
                    [br["y_s"].truncate(ct) for br, ct in zip(brs, cuts)],
                ]
                for el_b in (te, se):
                    col = []
                    for br, H, ct in zip(brs, H_list, cuts):
                        s_ev, known, _ = eval_weierstrass_on_branch(el_b, br, n_hensel - H)
                        assert known >= ct
                        col.append((br["F"].RX([]) if s_ev is None else s_ev).truncate(ct))
                    dvr_base.append(col)

                dim_base_dvr, _ = image_rank(cuts, fields, brs, dvr_base, c["F2"])
                assert dim_base_dvr - dim_A == base_w * c["F2"].deg

                def eval_dict(gdict):
                    cols = []
                    ords_map = {}
                    for nm, el in gdict.items():
                        col = []
                        ords = []
                        for br, H, ct in zip(brs, H_list, cuts):
                            s_ev, known, net = eval_weierstrass_on_branch(el, br, n_hensel - H)
                            assert known >= ct, f"Precision shortfall on {nm}: {known} < {ct}"
                            ords.append(str(net) if net is not None else f">={known}")
                            col.append((br["F"].RX([]) if s_ev is None else s_ev).truncate(ct))
                        ords_map[nm] = ords
                        cols.append(col)
                    return cols, ords_map

                p2_cols, p2_ords = eval_dict(p2_gens)
                p3_cols, p3_ords = eval_dict(p3_new_gens)

                # Verify Push-2 replay (56 == 56)
                gain_p2_w = span_gain_lazy(C, [te, se] + list(p2_gens.values()), d0c, kp)
                dim_p2_dvr, _ = image_rank(cuts, fields, brs, dvr_base + p2_cols, c["F2"])
                assert gain_p2_w == (dim_p2_dvr - dim_A) // c["F2"].deg == p2r["gain_per_point_weierstrass"] == 56

                # Verify Push-3 full closure (61 == 61 dual Weierstrass == DVR!)
                all_p3_els = [te, se] + list(p2_gens.values()) + list(p3_new_gens.values())
                gain_p3_w = span_gain_lazy(C, all_p3_els, d0c, kp)
                dim_p3_dvr, _ = image_rank(cuts, fields, brs, dvr_base + p2_cols + p3_cols, c["F2"])
                assert (dim_p3_dvr - dim_A) % c["F2"].deg == 0
                gain_p3_dvr = (dim_p3_dvr - dim_A) // c["F2"].deg
                assert gain_p3_w == gain_p3_dvr == 61, (gain_p3_w, gain_p3_dvr)

                new_u = (gain_p3_w - gain_p2_w) * r["geom_points"]
                open_u = (d0c - gain_p3_w) * r["geom_points"]
                assert new_u == 5 and open_u == 0
                all_ords = {}
                all_ords.update(p2_ords)
                all_ords.update(p3_ords)
                print(
                    f"  [PQ22R1 {van}] h={h} d={d0c} geo={r['geom_points']} | "
                    f"base={base_w} -> push2={gain_p2_w} -> push3 W={gain_p3_w} == DVR={gain_p3_dvr}/61 "
                    f"(+{new_u}, open={open_u}) [{time.time()-tc:.1f}s]",
                    flush=True,
                )
                recs.append({
                    "key": p2r["key"],
                    "h": h,
                    "idx": idx,
                    "rule": "PQ22R1_close",
                    "config": p2r["config"],
                    "vanishing_factor": van,
                    "kind": c["kind"],
                    "mu": c["mu"],
                    "geom_points": r["geom_points"],
                    "delta_per_point": d0c,
                    "n_branches": len(brs),
                    "n_hensel": n_hensel,
                    "max_H": max(H_list),
                    "nakayama_layer_passed": True,
                    "plane_dim": dim_A,
                    "ambient_dim": tot_dim,
                    "base_gain_per_point": base_w,
                    "prev_push2_gain_per_point": gain_p2_w,
                    "gain_per_point_weierstrass": gain_p3_w,
                    "gain_per_point_dvr": gain_p3_dvr,
                    "dual_rank_match": True,
                    "new_units_over_push2": new_u,
                    "open_units_after": open_u,
                    "cp": cp,
                    "kp": kp,
                    "push2_generators": list(p2_gens.keys()),
                    "push3_new_generators": list(p3_new_gens.keys()),
                    "branch_orders": all_ords,
                })
                break
            except PrecisionExhausted:
                cp *= 2
        else:
            raise RuntimeError(f"PrecisionExhausted on PQ22R1 {h}")
    return recs


def build_pq11_all_branch_gens(is_P, rx, K, u, y, pi, V, w, tp, ft, r0, rb, k):
    """Build the 32 Push-2 generators + 2 NEW Push-3 generators for PQ-11 on a certified branch."""
    def qdiv(num, den):
        return exact_quot(num, den, k)

    gR, tcR = translate_ser(rx, K, ft, tp, rx([r0]) + u, k)
    grho, tcrho = translate_ser(rx, K, ft, tp, rx([r0]), k)
    grb, tcrb = translate_ser(rx, K, ft, tp, rx([rb]), k)
    Fd, Dc, _, _, _, _ = invariants_ser(rx, K, ft, tp, k)
    thR_n, thR_d = th_ser(rx, K, gR, tcR, k)
    thrho_n, thrho_d = th_ser(rx, K, grho, tcrho, k)
    thrb_n, thrb_d = th_ser(rx, K, grb, tcrb, k)

    pi2 = pi.mul_low(pi, k)
    pi3 = pi2.mul_low(pi, k)
    V2 = V.mul_low(V, k)
    w3 = w.mul_low(w, k).mul_low(w, k)
    gR0_2 = gR[0].mul_low(gR[0], k)
    gR0_3 = gR0_2.mul_low(gR[0], k)
    gR0_4 = gR0_3.mul_low(gR[0], k)
    grb1_2 = grb[1].mul_low(grb[1], k)
    Dc2 = Dc.mul_low(Dc, k)
    Fd2 = Fd.mul_low(Fd, k)
    thrb_n2 = thrb_n.mul_low(thrb_n, k)
    thrb_d2 = thrb_d.mul_low(thrb_d, k)

    p2_gens = {
        "w^3/pi": qdiv(w3, pi),
        "pi^3/w": qdiv(pi3, w),
        "gR0^3/pi": qdiv(gR0_3, pi),
        "w/gR0": qdiv(w, gR[0]),
        "pi/gR0": qdiv(pi, gR[0]),
        "V/gR0^2": qdiv(V, gR0_2),
        "gR0^4/V": qdiv(gR0_4, V),
        "gR0*thR": qdiv(gR[0].mul_low(thR_n, k), thR_d),
        "w*thrho": qdiv(w.mul_low(thrho_n, k), thrho_d),
        "grho0/w": qdiv(grho[0], w),
        "w/grho0": qdiv(w, grho[0]),
        "V/grb0": qdiv(V, grb[0]),
        "grb0/V": qdiv(grb[0], V),
        "V*thrb": qdiv(V.mul_low(thrb_n, k), thrb_d),
        "Dc/pi": qdiv(Dc, pi),
        "pi^2/Dc": qdiv(pi2, Dc),
        "Dc^2/V": qdiv(Dc2, V),
        "V/Dc": qdiv(V, Dc),
        "Dc/gR0": qdiv(Dc, gR[0]),
        "grb1^2/Dc": qdiv(grb1_2, Dc),
        "grb1^2/pi": qdiv(grb1_2, pi),
        "grb1^2/gR0": qdiv(grb1_2, gR[0]),
        "(V*thrb)^2/Dc": qdiv(V2.mul_low(thrb_n2, k), Dc.mul_low(thrb_d2, k)),
        "(V*thrb)^2/pi": qdiv(V2.mul_low(thrb_n2, k), pi.mul_low(thrb_d2, k)),
        "Pr": qdiv(ft[4].mul_low(ft[4], k).mul_low(Dc, k), Fd2),
        "V*grb1*thrb/Dc": qdiv(V.mul_low(grb[1], k).mul_low(thrb_n, k), Dc.mul_low(thrb_d, k)),
        "Fd*V*thrb/Dc": qdiv(Fd.mul_low(V, k).mul_low(thrb_n, k), Dc.mul_low(thrb_d, k)),
        "Fd*V/Dc": qdiv(Fd.mul_low(V, k), Dc),
        "grb1*V/Dc": qdiv(grb[1].mul_low(V, k), Dc),
        "w^4/Dc": qdiv(w3.mul_low(w, k), Dc),
        "V*pi*thrb/Dc": qdiv(V.mul_low(pi, k).mul_low(thrb_n, k), Dc.mul_low(thrb_d, k)),
        "pi*gR0/Dc": qdiv(pi.mul_low(gR[0], k), Dc),
    }
    p3_new = {
        "grb1*V/(gR0*Dc)": qdiv(grb[1].mul_low(V, k), gR[0].mul_low(Dc, k)),
        "grb1*w/pi": qdiv(grb[1].mul_low(w, k), pi),
    }
    return p2_gens, p3_new


def reduced_cubic_tag_pq11(KL, rho, o_bar, w_bar, is_P):
    RX = fq_default_poly_ctx(KL)
    z = RX([KL(0), KL(1)])
    Pz = RX([KL(25), KL(6), KL(1)])
    Qz = RX([KL(25), KL(P - 6), KL(1)])
    W = Pz * Qz * RX([KL(25), KL(P - 1)])
    if is_P:
        Qp = rho * rho - KL(6) * rho + KL(25)
        dPp, dQp = KL(2) * rho + KL(6), KL(2) * rho - KL(6)
        dQz = RX([KL(P - 6), KL(2)])
        c0_pi = Qp * (rho * W + (rho - KL(25)) * z * Pz * Qz)
        cs_mod = -(rho - KL(25)) * Qp * rho * dPp * W
        ct_pi = (rho - KL(25)) * (Qp * z * Pz * dQz * RX([KL(25), KL(P - 1)]) - rho * dQp * W)
        q5 = c0_pi + w_bar * cs_mod + o_bar * ct_pi
        nat_poly, opp_poly, rhobar = Pz, Qz, KL(P - 6) - rho
    else:
        Pp = rho * rho + KL(6) * rho + KL(25)
        dQp, dPp = KL(2) * rho - KL(6), KL(2) * rho + KL(6)
        dPz = RX([KL(6), KL(2)])
        c0_pi = Pp * (rho * W + (rho - KL(25)) * z * Pz * Qz)
        ct_mod = -(rho - KL(25)) * Pp * rho * dQp * W
        cs_pi = (rho - KL(25)) * (Pp * z * dPz * Qz * RX([KL(25), KL(P - 1)]) - rho * dPp * W)
        q5 = c0_pi + w_bar * ct_mod + o_bar * cs_pi
        nat_poly, opp_poly, rhobar = Qz, Pz, KL(6) - rho
    cub, rem = divmod(q5, nat_poly)
    assert rem.is_zero()
    tags = []
    for fac, m in cub.factor()[1]:
        assert fac.degree() == 1
        x = -fac[0] / fac[1]
        tg = "R(rho)" if x == rho else ("rhobar" if x == rhobar else "reg")
        tags.append((tg, m, 1))
    tags.sort()
    return " ".join(f"{a}^{m}" for a, m, _ in tags)


def certify_pq11_centres():
    """Certify both PQ-11 (d=180) centres from 177/180 (Push-2) -> 180/180 (Push-3, open = 0)."""
    pq2_cert = json.load(open(PUSH2 / "certs" / "push2_pq_dvr_cert.json"))
    recs = []
    for pl in pq2_cert["places"]:
        tc = time.time()
        tag = pl["place"]
        is_P = (tag == "P=0")
        p2r = [r for r in pl["centres"] if r["rule"] == "PQ-11"][0]
        idx = p2r["idx"]
        n = p2r["n_used"]
        F_p, data, cs = enumerate_centres(pl["h"], WID)
        c = cs[idx]
        F2 = c["F2"]
        E, NT, NS, D = local_rows(data, c, n)
        dE = [j * E[j] for j in range(1, len(E))]

        brs, n_cert, H_list = certify_branches_strict(E, F2, c["mu"], min_n=n, max_n=n)
        assert n_cert == n and len(brs) == p2r["n_branches"] and max(H_list) == p2r["max_H"]
        delta_tot = p2r["delta_tot"]
        dim_A, tot_dim, _ = verify_nakayama_layer(brs, H_list, F2, c["mu"], delta_tot)
        assert delta_tot == 360 and tot_dim == 720

        cuts = [H - br["q_tot"] + 1 for br, H in zip(brs, H_list)]
        fields = [br["F"] for br in brs]
        g_u, g_y, g_T, g_S, g_w, g_tp = [], [], [], [], [], []
        p2_cols, p3_cols = {}, {}
        p2_ords, p3_ords = {}, {}
        cub_set = set()

        for br, H, cut in zip(brs, H_list, cuts):
            F = br["F"]
            rx, K = F.RX, F.K
            u, y, e = br["u_s"], br["y_s"], br["q_tot"]
            Hp = branch_eval(dE, br, n)
            avail = n - H
            den = Hp.mul_low(branch_eval([D], br, n), avail)
            hd = order(den)
            assert hd is not None and avail > hd
            k = avail - hd
            T, kT = exact_quot(branch_eval(NT, br, n).truncate(avail), den, avail)
            S_tau, kS = exact_quot(branch_eval(NS, br, n).truncate(avail), den, avail)
            assert min(kT, kS) >= cut
            r0 = br["emb"](c["r0"])
            s6 = K(6) if is_P else K(P - 6)
            rb = (-s6) - r0
            pi_s = u.mul_low(rx([K(2) * r0 + s6]) + u, k).truncate(k)
            b_s = rx([br["emb"](c["beta"])]) + y
            V_s = (b_s - T).truncate(k) if is_P else T.truncate(k)
            o_s = T.truncate(k) if is_P else (b_s - T).truncate(k)
            w_s, kw = exact_quot(V_s, pi_s, k)
            tau_pi, kt = exact_quot(S_tau, pi_s, k)
            k_min = min(kw, kt)
            w_bar = w_s[0] if order(w_s) == 0 else K(0)
            o_bar = o_s[0] if order(o_s) == 0 else K(0)
            cub_set.add(reduced_cubic_tag_pq11(K, r0, o_bar, w_bar, is_P))

            ft = []
            for A, Bc, Cc in TRIP:
                A_s = eval_poly_in_u(K, rx, A, r0, u, e, k)
                B_s = eval_poly_in_u(K, rx, Bc, r0, u, e, k)
                C_s = eval_poly_in_u(K, rx, Cc, r0, u, e, k)
                fi = (A_s + B_s.mul_low(b_s, k) + C_s.mul_low(T, k)).truncate(k)
                fti, kf = exact_quot(fi, pi_s, k)
                ft.append(fti)
                k_min = min(k_min, kf)
            assert k_min >= cut
            ft = [el.truncate(k_min) for el in ft]
            tau_pi = tau_pi.truncate(k_min)
            w_s = w_s.truncate(k_min)
            pi_s = pi_s.truncate(k_min)
            V_s = V_s.truncate(k_min)

            p2_ex, p3_ex = build_pq11_all_branch_gens(is_P, rx, K, u, y.truncate(k_min), pi_s, V_s, w_s, tau_pi, ft, r0, rb, k_min)
            for nm, (el, kel) in p2_ex.items():
                assert kel >= cut
                ov = order(el)
                p2_ords.setdefault(nm, []).append(str(ov) if ov is not None else f">={kel}")
                p2_cols.setdefault(nm, []).append(el.truncate(cut))
            for nm, (el, kel) in p3_ex.items():
                assert kel >= cut
                ov = order(el)
                p3_ords.setdefault(nm, []).append(str(ov) if ov is not None else f">={kel}")
                p3_cols.setdefault(nm, []).append(el.truncate(cut))

            g_u.append(u.truncate(cut))
            g_y.append(y.truncate(cut))
            g_T.append(T.truncate(cut))
            g_S.append(S_tau.truncate(cut))
            g_w.append(w_s.truncate(cut))
            g_tp.append(tau_pi.truncate(cut))

        assert cub_set == {"R(rho)^1 reg^1 rhobar^1"}, cub_set
        pq1_gens = [g_u, g_y, g_T, g_S, g_w, g_tp]
        pq2_gens = pq1_gens + list(p2_cols.values())
        pq3_gens = pq2_gens + list(p3_cols.values())

        dim_base, _ = image_rank(cuts, fields, brs, [g_u, g_y, g_T, g_S], F2)
        dim_pq1, _ = image_rank(cuts, fields, brs, pq1_gens, F2)
        dim_pq2, _ = image_rank(cuts, fields, brs, pq2_gens, F2)
        dim_pq3, _ = image_rank(cuts, fields, brs, pq3_gens, F2)
        # Independent second rank engine check on full PQ-11 Push-3 algebra!
        dim_pq3_ind, tot_ind = independent_closure_rank(cuts, fields, brs, pq3_gens, F2)
        assert dim_pq3 == dim_pq3_ind == tot_dim == tot_ind == 720

        base_tot = dim_base - dim_A
        pq1_tot = dim_pq1 - dim_A
        pq2_tot = dim_pq2 - dim_A
        pq3_tot = dim_pq3 - dim_A
        assert base_tot == p2r["base_tot"] == 218
        assert pq1_tot == p2r["pq1_tot"] == 282
        assert pq2_tot == p2r["pq2_tot"] == 354
        assert pq3_tot == delta_tot == 360

        new_u = pq3_tot - pq2_tot
        open_u = delta_tot - pq3_tot
        assert new_u == 6 and open_u == 0
        print(
            f"  [PQ-11 {tag:3s} #{idx}] d=180 geo={F2.deg} | "
            f"base=109 -> pq1=141 -> pq2=177 -> pq3 DVR={pq3_tot//F2.deg} == Ind={(dim_pq3_ind - dim_A)//F2.deg}/180 "
            f"(dim={dim_pq3}/{tot_dim}, +{new_u}, open={open_u}) [{time.time()-tc:.1f}s]",
            flush=True,
        )
        all_ords = {}
        all_ords.update(p2_ords)
        all_ords.update(p3_ords)
        recs.append({
            "place": tag,
            "h": pl["h"],
            "idx": idx,
            "rule": "PQ-11_close",
            "kind": c["kind"],
            "d_res": c["d_res"],
            "geo": F2.deg,
            "mu": c["mu"],
            "beta": str(c["beta"]),
            "cubic_configs": sorted(cub_set),
            "n_used": n,
            "n_branches": len(brs),
            "max_H": max(H_list),
            "nakayama_layer_passed": True,
            "plane_dim": dim_A,
            "ambient_dim": tot_dim,
            "delta_pt": 180,
            "delta_tot": delta_tot,
            "base_pt": 109,
            "base_tot": base_tot,
            "pq1_pt": 141,
            "pq1_tot": pq1_tot,
            "pq2_pt": 177,
            "pq2_tot": pq2_tot,
            "pq3_pt": 180,
            "pq3_tot": pq3_tot,
            "dim_pq3_primary": dim_pq3,
            "dim_pq3_independent": dim_pq3_ind,
            "dual_rank_match": True,
            "new_units_over_push2": new_u,
            "open_units_after": open_u,
            "push2_generators": list(p2_cols.keys()),
            "push3_new_generators": list(p3_cols.keys()),
            "branch_orders": all_ords,
        })
    return recs


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    sym_path = HERE / "certs" / "push3_stream1_sym.json"
    assert sym_path.exists(), "Run p4_push3_stream1_sym.py first!"

    print("=== Stream 1A: PQ22R1 (other_122, 2 centres, d=61: 56 -> 61/61) ===", flush=True)
    pq22_recs = certify_pq22r1_centres()

    print("\n=== Stream 1B: PQ-11 (PQ=0, 2 centres, d=180: 177 -> 180/180) ===", flush=True)
    pq11_recs = certify_pq11_centres()

    pq22_new = sum(r["new_units_over_push2"] for r in pq22_recs)
    pq22_open = sum(r["open_units_after"] for r in pq22_recs)
    pq11_new = sum(r["new_units_over_push2"] for r in pq11_recs)
    pq11_open = sum(r["open_units_after"] for r in pq11_recs)
    tot_new = pq22_new + pq11_new
    tot_open = pq22_open + pq11_open
    assert pq22_new == 10 and pq22_open == 0
    assert pq11_new == 12 and pq11_open == 0
    assert tot_new == 22 and tot_open == 0

    cert = {
        "task": "Paper 4 Exact Genus Push-3 — Stream 1 (PQ22R1 +10 & PQ-11 +12 -> +22/22, open=0)",
        "prime": P,
        "f22_negative_selftest_passed": True,
        "summary": {
            "PQ22R1_centres": len(pq22_recs),
            "PQ22R1_new_over_push2": pq22_new,
            "PQ22R1_open_after": pq22_open,
            "PQ11_centres": len(pq11_recs),
            "PQ11_new_over_push2": pq11_new,
            "PQ11_open_after": pq11_open,
            "stream1_total_new_over_push2": tot_new,
            "stream1_total_open_after": tot_open,
        },
        "PQ22R1_centres": pq22_recs,
        "PQ11_centres": pq11_recs,
        "elapsed_sec": round(time.time() - t0, 2),
        "sym_cert_sha256": hashlib.sha256(sym_path.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({cert['elapsed_sec']}s): Stream 1 proved +{tot_new}/22 (PQ22R1 +{pq22_new}/10, PQ-11 +{pq11_new}/12; open={tot_open}). Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
