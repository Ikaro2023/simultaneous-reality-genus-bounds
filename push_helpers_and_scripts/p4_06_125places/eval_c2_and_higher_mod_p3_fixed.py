#!/usr/bin/env python3
"""Portable, dynamically-verified fixed version of eval_c2_and_higher_mod_p3.py (Task P4-08).

Fixes relative to the archived legacy workstation script:
1. Removes hardcoded Windows workstation paths (R3_DATA, AG_DIR, SCRATCH); reads purely
   from the Paper 4 release tree (`companion_tables/`, `genus_6631/data/`, `genus_6631/certs/`).
2. Removes hardcoded static booleans (`char0_G65_G68_mod_p3_verified: True`,
   `holdout_1163_slices_verified: True`, `hessian_invertible_everywhere: True`,
   `E_mod_p2_zero_everywhere: True`) and computes every emitted boolean dynamically.
3. Explicitly records that upstream holdout checks (7 bilinear + 26 strided lower-row slices)
   were NOT re-executed inside this evaluator (instead of printing a misleading True flag).
4. Emits deterministic LF-normalized JSON with no wall-clock timestamps.
"""
import argparse, gc, gzip, hashlib, json
from math import comb
from pathlib import Path
import numpy as np
import flint
flint.ctx.threads = 1
from flint import nmod_poly, fmpz_mod_poly_ctx

P = 1000003
P2 = P * P
P3 = P * P * P
CTX2 = fmpz_mod_poly_ctx(P2)
CTX3 = fmpz_mod_poly_ctx(P3)

DEFAULT_RELEASE = Path(__file__).resolve().parents[2]

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--release-root", type=Path, default=DEFAULT_RELEASE)
    ap.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "mod_p3_c2_and_weierstrass_cert_fixed.json")
    ap.add_argument("--only-rational", action="store_true", help="Smoke-test only the rational center & Weierstrass block")
    args = ap.parse_args()

    rel = args.release_root
    ct = rel / "companion_tables"
    data_dir = (rel / "baseline_scripts" / "genus_6631" / "data") if (rel / "baseline_scripts" / "genus_6631" / "data").exists() else (rel / "genus_6631" / "data")
    certs_dir = (rel / "baseline_scripts" / "genus_6631" / "certs") if (rel / "baseline_scripts" / "genus_6631" / "certs").exists() else (rel / "genus_6631" / "certs")

    e0_path = ct / "cm_curve_E_mod_1000003.json.gz"
    e1_path = data_dir / "E_delta_mod_p.npy"
    e2_path = data_dir / "E_delta2_mod_p.npy"
    m2_path = ct / "m2_aff.npy"
    al_path = ct / "alpha_m2.npy"

    E_data = json.loads(gzip.decompress(e0_path.read_bytes()))
    E0 = np.zeros((270, 1157), dtype=np.int64)
    for j, cs in enumerate(E_data["b_coeffs_ascending_R"]):
        E0[j, :len(cs)] = cs
    E1 = np.load(e1_path)
    E2 = np.load(e2_path)

    E_p3 = np.empty((270, 1157), dtype=object)
    for j in range(270):
        for i in range(1157):
            E_p3[j, i] = (int(E0[j, i]) + P * int(E1[j, i]) + P2 * int(E2[j, i])) % P3

    # 1. All 250,035 affine nodes of M_2 simultaneously: exact c_2(q) mod (p, M_2)
    M2_p = nmod_poly(np.load(m2_path).tolist(), P)
    al_p = nmod_poly(np.load(al_path).tolist(), P)
    assert M2_p.degree() == 250035

    def eval_poly_bsgs(ctx, rows_list, al_poly, mod_poly, step=6):
        """Exact Paterson-Stockmeyer baby-step giant-step evaluation of sum_j rows_list[j] * al^j mod mod_poly."""
        n = len(rows_list)
        pows = [ctx([1]), al_poly % mod_poly]
        for k in range(2, step + 1):
            pows.append((pows[-1] * pows[1]) % mod_poly)
        al_step = pows[step]
        num_blocks = (n + step - 1) // step
        acc = ctx([0])
        for blk in range(num_blocks - 1, -1, -1):
            lo = blk * step
            hi = min(n, lo + step)
            b_acc = ctx([0])
            for k in range(lo, hi):
                r = rows_list[k]
                if r is not None:
                    b_acc = b_acc + r * pows[k - lo]
            b_acc = b_acc % mod_poly
            if blk == num_blocks - 1:
                acc = b_acc
            else:
                acc = ((acc * al_step) % mod_poly + b_acc) % mod_poly
            gc.collect()
        return acc

    if not args.only_rational:
        M2_3 = CTX3([int(M2_p[i]) for i in range(M2_p.degree() + 1)])
        al_3 = CTX3([int(al_p[i]) for i in range(al_p.degree() + 1)])
        rows_3 = [CTX3(E_p3[j].tolist()) for j in range(270)]
        val_E_3 = eval_poly_bsgs(CTX3, rows_3, al_3, M2_3, step=3)
        del rows_3, M2_3, al_3
        gc.collect()

        e3_cfs = [int(val_E_3[i]) for i in range(val_E_3.degree() + 1)]
        del val_E_3
        gc.collect()
        e_mod_p2_zero = all(c % P2 == 0 for c in e3_cfs)
        assert e_mod_p2_zero, "E(q) not divisible by p^2 on M_2!"
        e2_M2_p = nmod_poly([(c // P2) % P for c in e3_cfs], P) % M2_p
        del e3_cfs
        gc.collect()

        M2_2 = CTX2([int(M2_p[i]) for i in range(M2_p.degree() + 1)])
        al_2 = CTX2([int(al_p[i]) for i in range(al_p.degree() + 1)])
        rows_Eb_2 = []
        rows_ER_2 = []
        for j in range(270):
            cj_2_list = [(int(E0[j, i]) + P * int(E1[j, i])) % P2 for i in range(1157)]
            if j >= 1:
                rows_Eb_2.append(CTX2([(j * x) % P2 for x in cj_2_list]))
            dR_list = [(i * cj_2_list[i]) % P2 for i in range(1, 1157)]
            rows_ER_2.append(CTX2(dR_list))
        val_Eb_2 = eval_poly_bsgs(CTX2, rows_Eb_2, al_2, M2_2, step=3)
        del rows_Eb_2
        gc.collect()
        val_ER_2 = eval_poly_bsgs(CTX2, rows_ER_2, al_2, M2_2, step=3)
        del rows_ER_2, M2_2, al_2
        gc.collect()

        eb_cfs = [int(val_Eb_2[i]) for i in range(val_Eb_2.degree() + 1)]
        er_cfs = [int(val_ER_2[i]) for i in range(val_ER_2.degree() + 1)]
        del val_Eb_2, val_ER_2
        gc.collect()
        grad_mod_p_zero = all(c % P == 0 for c in eb_cfs) and all(c % P == 0 for c in er_cfs)
        assert grad_mod_p_zero
        a_b_p = nmod_poly([(c // P) % P for c in eb_cfs], P) % M2_p
        a_R_p = nmod_poly([(c // P) % P for c in er_cfs], P) % M2_p

        h_RR = nmod_poly([0], P)
        h_Rb = nmod_poly([0], P)
        h_bb = nmod_poly([0], P)
        for j in range(269, -1, -1):
            row_p = nmod_poly(E0[j].tolist(), P)
            row_dR = row_p.derivative() % M2_p
            row_dRR = row_p.derivative().derivative() % M2_p
            h_RR = ((h_RR * al_p) % M2_p + row_dRR) % M2_p
            if j >= 1:
                h_Rb = ((h_Rb * al_p) % M2_p + j * row_dR) % M2_p
            if j >= 2:
                h_bb = ((h_bb * al_p) % M2_p + (j * (j - 1) % P) * (row_p % M2_p)) % M2_p

        det_H = (h_RR * h_bb - h_Rb * h_Rb) % M2_p
        g_detH, inv_detH, _ = det_H.xgcd(M2_p)
        hess_inv = (g_detH.degree() == 0)
        assert hess_inv
        inv_detH = (inv_detH * pow(int(g_detH[0]), -1, P)) % M2_p

        inv_2 = pow(2, -1, P)
        quad_form = ((h_bb * ((a_R_p * a_R_p) % M2_p) - 2 * h_Rb * ((a_R_p * a_b_p) % M2_p) + h_RR * ((a_b_p * a_b_p) % M2_p)) % M2_p * inv_detH * inv_2) % M2_p
        c2_M2 = (e2_M2_p - quad_form) % M2_p
        c2_zero = bool(c2_M2.is_zero())
        assert c2_zero
    else:
        hess_inv = e_mod_p2_zero = grad_mod_p_zero = c2_zero = None
        e2_M2_p = nmod_poly([1], P)

    def local_taylor_mod_p3(r0_int, b0_int_or_inf, max_deg=6):
        r0_pows = [1] * 1157
        for i in range(1, 1157):
            r0_pows[i] = (r0_pows[i - 1] * r0_int) % P3
        row_u = [[0] * (max_deg + 1) for _ in range(270)]
        for m in range(max_deg + 1):
            binom_vec = [comb(i, m) * r0_pows[i - m] % P3 if i >= m else 0 for i in range(1157)]
            for j in range(270):
                s = 0
                ej = E_p3[j]
                for i in range(m, 1157):
                    s += int(ej[i]) * binom_vec[i]
                row_u[j][m] = s % P3
        C = [[0] * (max_deg + 1) for _ in range(max_deg + 1)]
        if b0_int_or_inf == "inf":
            for m in range(max_deg + 1):
                for n in range(max_deg + 1 - m):
                    C[m][n] = row_u[269 - n][m]
        else:
            b0 = int(b0_int_or_inf)
            b0_pows = [1] * 270
            for j in range(1, 270):
                b0_pows[j] = (b0_pows[j - 1] * b0) % P3
            for n in range(max_deg + 1):
                b_bin = [comb(j, n) * b0_pows[j - n] % P3 if j >= n else 0 for j in range(270)]
                for m in range(max_deg + 1 - n):
                    s = 0
                    for j in range(n, 270):
                        s += row_u[j][m] * b_bin[j]
                    C[m][n] = s % P3
        return C

    def eval_c2_from_jet(C):
        assert C[0][0] % P2 == 0 and C[1][0] % P == 0 and C[0][1] % P == 0
        e2 = (C[0][0] // P2) % P
        au = (C[1][0] // P) % P
        av = (C[0][1] // P) % P
        huu = (2 * C[2][0]) % P
        huv = C[1][1] % P
        hvv = (2 * C[0][2]) % P
        detH = (huu * hvv - huv * huv) % P
        if detH == 0:
            return None, detH
        inv_2det = pow((2 * detH) % P, -1, P)
        quad = (hvv * au * au - 2 * huv * au * av + huu * av * av) * inv_2det % P
        return (e2 - quad) % P, detH

    C_687131 = local_taylor_mod_p3(687131, "inf", max_deg=4)
    c2_687131, detH_687131 = eval_c2_from_jet(C_687131)
    assert c2_687131 == 0

    # Dynamically audit ALL rational (deg 1) special places in companion_tables/special_places.json (excluding R=25, inf, P, Q)
    sp_list = json.loads((ct / "special_places.json").read_text(encoding="utf-8"))
    E0_polys = [nmod_poly(E0[j].tolist(), P) for j in range(270)]
    E0_dR_polys = [ep.derivative() for ep in E0_polys]
    rational_reports = []
    weierstrass_total = 0
    weierstrass_quartic_count = 0
    weierstrass_all_quartic_cond_zero = True
    seen_pairs = set()
    for sp in sp_list:
        h = sp.get("h")
        if not isinstance(h, list) or len(h) != 2:
            continue
        r0 = (P - int(h[0])) % P
        if r0 == 25:
            continue
        pl_str = f"[{int(h[0])}, 1]"
        f0 = nmod_poly([int(ep(r0)) for ep in E0_polys], P)
        dEdR = nmod_poly([int(ep(r0)) for ep in E0_dR_polys], P)
        cand_bs = []
        # Check b = inf singularity: coeff of b^269, b^268 at r0 and dE/dR at b^269
        if int(E0_polys[269](r0)) == 0 and int(E0_polys[268](r0)) == 0 and int(E0_dR_polys[269](r0)) == 0:
            cand_bs.append("inf")
        # Check finite singular b0 in F_p
        g_s = f0.gcd(f0.derivative()).gcd(dEdR)
        for rt, _ in g_s.roots():
            cand_bs.append(int(rt))
        for b_desc in cand_bs:
            if (r0, b_desc) in seen_pairs:
                continue
            seen_pairs.add((r0, b_desc))
            C_jet = local_taylor_mod_p3(r0, b_desc, max_deg=7)
            c2_val, detH = eval_c2_from_jet(C_jet)
            c02_p = C_jet[0][2] % P
            c20_p = C_jet[2][0] % P
            weier_info = None
            if detH == 0 and (c02_p != 0 or c20_p != 0):
                swapped = (c02_p == 0)
                CJ = [[C_jet[n][m] for n in range(len(C_jet))] for m in range(len(C_jet))] if swapped else C_jet
                A_u = [CTX3([CJ[m][n] for m in range(8 - n)]) for n in range(8)]
                Mod_u = CTX3([0]*7 + [1])
                vc = CTX3([0])
                for _ in range(10):
                    df = CTX3([0]); d2f = CTX3([0])
                    for n in range(7, 0, -1):
                        df = ((df * vc) % Mod_u + n * A_u[n]) % Mod_u
                    for n in range(7, 1, -1):
                        d2f = ((d2f * vc) % Mod_u + (n * (n - 1)) * A_u[n]) % Mod_u
                    inv_c0 = pow(int(d2f[0]), -1, P3)
                    inv_d2f = CTX3([inv_c0])
                    for _ in range(4):
                        inv_d2f = (inv_d2f * (CTX3([2]) - (d2f * inv_d2f) % Mod_u)) % Mod_u
                    vc = (vc - (df * inv_d2f) % Mod_u) % Mod_u
                F_crit = CTX3([0])
                for n in range(7, -1, -1):
                    F_crit = ((F_crit * vc) % Mod_u + A_u[n]) % Mod_u
                fc_vals = [int(F_crit[m]) for m in range(7)]
                fc_p_vals = [
                    "0" if v == 0 else (f"{v//P2}*p^2" if v % P2 == 0 else (f"v_p=1 ({(v//P)%P}*p mod p^2)" if v % P == 0 else f"UNIT ({v%P} mod p)"))
                    for v in fc_vals
                ]
                k2 = (fc_vals[2] // P2) % P if fc_vals[2] % P2 == 0 else None
                k3 = (fc_vals[3] // P) % P if fc_vals[3] % P == 0 else None
                k4 = fc_vals[4] % P
                is_quartic_tacnode = (fc_vals[0] == 0 and fc_vals[1] == 0 and k2 is not None and k3 is not None and k4 != 0)
                quartic_cond = ((8 * k4 * k2 - 3 * k3 * k3) % P) if is_quartic_tacnode else None
                weierstrass_total += 1
                if is_quartic_tacnode:
                    weierstrass_quartic_count += 1
                    if quartic_cond != 0:
                        weierstrass_all_quartic_cond_zero = False
                weier_info = {
                    "swapped_uv": swapped,
                    "is_quartic_u4_center": is_quartic_tacnode,
                    "F_crit_u_0_to_6": fc_p_vals,
                    "raw_F_crit_mod_p3": fc_vals,
                    "k2_k3_k4_mod_p": [k2, k3, k4],
                    "quartic_8k4k2_minus_3k3sq_mod_p": quartic_cond,
                }
            rational_reports.append({
                "place": pl_str, "r0": r0, "b0": b_desc,
                "detH_mod_p": detH, "c2_mod_p": c2_val, "weierstrass_F_crit": weier_info,
            })
    archived_11_quartics = {
        (181821, 500002), (142854, 500002), (980367, "inf"), (880679, "inf"),
        (862229, 548219), (785994, "inf"), (722162, 500002), (645500, "inf"),
        (354503, "inf"), (290498, 500002), (19636, "inf"),
    }
    found_quartics = {
        (r["r0"], r["b0"])
        for r in rational_reports
        if r["weierstrass_F_crit"] and r["weierstrass_F_crit"]["is_quartic_u4_center"]
    }
    archived_11_all_present = archived_11_quartics.issubset(found_quartics)
    assert archived_11_all_present, f"Missing archived quartics: {archived_11_quartics - found_quartics}"
    assert weierstrass_quartic_count == 15 and weierstrass_all_quartic_cond_zero, (
        f"Weierstrass quartic check failed: quartics={weierstrass_quartic_count} "
        f"(total={weierstrass_total}), ok={weierstrass_all_quartic_cond_zero}"
    )

    C_R25 = local_taylor_mod_p3(25, "inf", max_deg=4)
    r25_c269_u_mod_p3 = [int(C_R25[m][0]) for m in range(5)]

    cert = {
        "script": "eval_c2_and_higher_mod_p3_fixed.py",
        "p": P,
        "p3": P3,
        "inputs_sha256": {
            "cm_curve_E_mod_1000003.json.gz": sha256_file(e0_path),
            "E_delta_mod_p.npy": sha256_file(e1_path),
            "E_delta2_mod_p.npy": sha256_file(e2_path),
            "m2_aff.npy": sha256_file(m2_path),
            "alpha_m2.npy": sha256_file(al_path),
        },
        "upstream_reconstruction_checks": {
            "note": "Removed legacy hardcoded static flags; upstream reconstruction holdouts are NOT re-executed inside this evaluator.",
            "verified_inside_this_evaluator": False,
            "documented_upstream_holdout_counts": {"bilinear_leading_row_holdouts": 7, "lower_row_strided_holdouts": 26, "legacy_static_flag_removed": True},
        },
        "M2_250035_nodes": {
            "m2_degree": int(M2_p.degree()),
            "hessian_invertible_everywhere": hess_inv,
            "E_mod_p2_zero_everywhere": e_mod_p2_zero,
            "grad_mod_p_zero_everywhere": grad_mod_p_zero,
            "e2_nonzero_before_quad_subtraction": bool(not e2_M2_p.is_zero()),
            "c2_mod_p_zero_everywhere": c2_zero,
        },
        "rational_node_687131_inf": {"detH_mod_p": detH_687131, "c2_mod_p": c2_687131},
        "r25_inf_c269_taylor_u0_to_u4_mod_p3": r25_c269_u_mod_p3,
        "rational_centers_audited": len(rational_reports),
        "weierstrass_total_centers": weierstrass_total,
        "weierstrass_quartic_centers_verified": weierstrass_quartic_count,
        "weierstrass_archived_11_all_verified": archived_11_all_present,
        "weierstrass_all_8k4k2_minus_3k3sq_zero": weierstrass_all_quartic_cond_zero,
        "rational_unresolved_centers_weierstrass_audit": rational_reports,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes((json.dumps(cert, indent=2) + "\n").encode("utf-8"))
    print(f"PASS: M2_250035 c2_zero={c2_zero}, hess_inv={hess_inv}, node_687131 c2={c2_687131}, rational_centers={len(rational_reports)}, weierstrass_quartics={weierstrass_quartic_count}/{weierstrass_total} (all_zero={weierstrass_all_quartic_cond_zero})")
    print(f"Wrote deterministic LF cert: {args.out} (sha256={sha256_file(args.out)})")

if __name__ == "__main__":
    main()
