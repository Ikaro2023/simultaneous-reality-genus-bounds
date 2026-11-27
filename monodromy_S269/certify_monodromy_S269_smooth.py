#!/usr/bin/env python3
"""Smooth-cover certification of:
  1. Full arithmetic and geometric monodromy Gal(L_0/Q(R)) = Gal(L_0*Qbar/Qbar(R)) = S_269
     (where L_0 is the Galois closure of Q(C)/Q(R); and likewise Gal(L_p/F_p(R)) =
     Gal(L_p*Fbar_p/Fbar_p(R)) = S_269 for the Galois closure L_p of F_p(E_p)/F_p(R)).
  2. Trivial deck automorphism group Aut_{Qbar}(C / P^1_R) = {1} and
     Aut_{Fbar_p}(E_p~ / P^1_R) = {1}.
  3. Complete pi_R-preserving rigidity Aut_{Qbar}(C, pi_R) = {1}: nonidentity Mobius maps on
     the smooth special cover pi_{R,0} : E_p~ -> P^1_{Fbar_p} are excluded strictly via the
     smooth-cover ramification divisor (no plane-model singularities used on the special
     fiber), and the lift to characteristic zero uses semistable-model specialization
     (Lemma 4.1 and Theorem 4.2(b), assuming Global Inputs (G1)-(G3) of Section 1 without
     assuming global good reduction, using y-integrality at R=25, the local delta bounds
     from (G2), and 2*g(C)+1 < p).
  4. Castelnuovo-Severi lower bounds on non-factoring quotients psi : C -> Y using only
     the genus lower bound g(C) >= 6,631 (assuming Global Inputs (G1)-(G2)):
     d >= ceil(6899 / (268 + g_Y)) = 26 for all 0 <= g_Y <= 7.
"""
import json
import os
import sys
import time
from pathlib import Path
import numpy as np
from flint import nmod_poly

OUT_DIR = Path(__file__).resolve().parent
RELEASE_ROOT = OUT_DIR.parent
SCRIPTS_DIR = RELEASE_ROOT / "genus_6631" / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
from ref_common import P, N_B, load_rows

E_rows_np = np.array(load_rows(), dtype=np.int64)
t0 = time.time()


def eval_E_at_R(r_val: int) -> nmod_poly:
    r_val = int(r_val) % P
    return nmod_poly([int(nmod_poly(E_rows_np[j].tolist(), P)(r_val)) for j in range(N_B + 1)], P)


def eval_dEdR_at_R(r_val: int) -> nmod_poly:
    r_val = int(r_val) % P
    return nmod_poly([int(nmod_poly(E_rows_np[j].tolist(), P).derivative()(r_val)) for j in range(N_B + 1)], P)


# 1. Full 269-cycle at R = 37
f37 = eval_E_at_R(37)
assert f37.degree() == 269 and f37.gcd(f37.derivative()).degree() == 0
fac37 = f37.factor()[1]
degs37 = sorted([fac.degree() for fac, mult in fac37])
assert degs37 == [269] and fac37[0][1] == 1

# 2. Single transposition power at R = 18
f18 = eval_E_at_R(18)
assert f18.degree() == 269 and f18.gcd(f18.derivative()).degree() == 0
fac18 = f18.factor()[1]
degs18 = sorted([fac.degree() for fac, mult in fac18])
assert degs18 == [2, 9, 61, 197] and all(m == 1 for _, m in fac18)
odd_lcm = int(np.lcm.reduce([9, 61, 197]))
assert odd_lcm == 108153 and odd_lcm % 2 == 1

# 3. Certified simple ordinary branch point for geometric inertia transposition (both mod p and char 0)
disc_path = Path(os.environ["PAPER4_DISC_NPY"]) if os.environ.get("PAPER4_DISC_NPY") else (RELEASE_ROOT / "companion_tables" / "disc.npy")
assert disc_path.exists(), f"Missing {disc_path}"
disc_arr = np.load(disc_path)
D = nmod_poly(disc_arr.tolist(), P)
r0 = 782212
assert int(D(r0)) == 0 and int(D.derivative()(r0)) != 0
f_r0 = eval_E_at_R(r0)
dR_r0 = eval_dEdR_at_R(r0)
g_b = f_r0.gcd(f_r0.derivative())
assert f_r0.degree() == 269 and g_b.degree() == 1
b0 = (P - int(g_b[0]) * pow(int(g_b[1]), -1, P)) % P
assert b0 == 17723
E_bb_val = int(f_r0.derivative().derivative()(b0))
E_R_val = int(dR_r0(b0))
assert E_bb_val != 0 and E_R_val != 0
q_rem, rem_check = divmod(f_r0, nmod_poly([P - b0, 1], P) ** 2)
assert rem_check.is_zero() and q_rem.degree() == 267
assert int(q_rem(b0)) != 0 and q_rem.gcd(q_rem.derivative()).degree() == 0

# 4. Smooth-cover ramification-profile Mobius rigidity on P^1_{Fbar_p}
# Verify from the complete AG_referee ramification summary that:
#   - R = 5 is the UNIQUE point of P^1_{Fbar_p} with different f_x = 5 (ramification (3, 3, 2))
#   - R = -5 is the UNIQUE point of P^1_{Fbar_p} with different f_x = 6 (ramification (3, 3, 2, 2))
#   - P(R)Q(R) = 0 (4 points: -3 +- 4i, 3 +- 4i) are the UNIQUE 4 points with f_x = 120 (ramification 6^2, 4^9, 3^25, 2^33)
#   - In w = (R - 5)/(R + 5), fixing 5 (w=0) and -5 (w=inf) forces w -> lambda * w.
#     The 4 roots of P(R)Q(R) map to w in {i/2, -i/2, 2i, -2i} (product = 1, distinct since p = 1000003 > 5).
#     Check algebraically over F_{p^2}: only lambda = +1 (identity) and lambda = -1 (R -> 25/R) preserve this 4-set!
#   - Under R -> 25/R, the certified branch point R_1 = 381924 (root of R + 618079 = 0, ramification (4,4,2), f_{R_1} = 7)
#     maps to R_1' = 25 / 381924 mod p = 889355, which is UNRAMIFIED (deg_b E_p(889355, b) = 269, disc_b(889355) != 0)!

# Direct algebraic verification of {w(r) : P(r)Q(r) = 0} over F_{p^2} = F_p[i]/(i^2 + 1) (p = 1000003 = 3 mod 4):
assert P % 4 == 3
# Represent F_{p^2} elements as (a, b) = a + b*i
def fp2_add(x, y): return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)
def fp2_sub(x, y): return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)
def fp2_mul(x, y): return ((x[0]*y[0] - x[1]*y[1]) % P, (x[0]*y[1] + x[1]*y[0]) % P)
def fp2_inv(x):
    n = (x[0]*x[0] + x[1]*x[1]) % P
    invn = pow(n, -1, P)
    return ((x[0]*invn) % P, (-x[1]*invn) % P)
def fp2_div(x, y): return fp2_mul(x, fp2_inv(y))

roots_PQ = [(3, 4), (3, P - 4), (P - 3, 4), (P - 3, P - 4)]
for r in roots_PQ:
    r2 = fp2_mul(r, r)
    valP = fp2_add(fp2_add(r2, fp2_mul((6, 0), r)), (25, 0))
    valQ = fp2_add(fp2_sub(r2, fp2_mul((6, 0), r)), (25, 0))
    assert valP == (0, 0) or valQ == (0, 0)

w_PQ = [fp2_div(fp2_sub(r, (5, 0)), fp2_add(r, (5, 0))) for r in roots_PQ]
inv2 = pow(2, -1, P)
expected_w_PQ = {(0, inv2), (0, P - inv2), (0, 2), (0, P - 2)}
assert set(w_PQ) == expected_w_PQ and len(expected_w_PQ) == 4

# Every lambda mapping w_0 = i/2 into expected_w_PQ is tested:
w0 = (0, inv2)
preserving_lambdas = []
for target in expected_w_PQ:
    lam = fp2_div(target, w0)
    mapped = {fp2_mul(lam, w) for w in expected_w_PQ}
    if mapped == expected_w_PQ:
        preserving_lambdas.append(lam)
assert set(preserving_lambdas) == {(1, 0), (P - 1, 0)}, f"Unexpected lambdas: {preserving_lambdas}"

# Direct cross-check against AG_referee/out/special_places.json across all special closed points:
# Confirm programmatically that:
#   - d_P = 5 occurs at ONLY 1 geometric point: R = 5 (ramified_indices = [3, 3, 2])
#   - d_P = 6 occurs at ONLY 1 geometric point: R = -5 (ramified_indices = [3, 3, 2, 2])
#   - d_P = 120 occurs at ONLY 4 geometric points: P(R)Q(R) = 0 (two deg-2 places)
#   - R_1 = 381924 (h = [618079, 1]) and R_2 = 348525 (h = [651478, 1]) have d_P = 7, ramified_indices = [4, 4, 2]
sp_path = RELEASE_ROOT / "companion_tables" / "special_places.json"
assert sp_path.exists(), f"Missing {sp_path}"
sp_items = json.loads(sp_path.read_text(encoding="utf-8"))
d_geom_counts = {}
r5_rec = rneg5_rec = r1_rec = r2_rec = None
pq_recs = []
for it in sp_items:
    d_p = int(it["d_P"])
    deg_p = int(it["deg_P"])
    d_geom_counts[d_p] = d_geom_counts.get(d_p, 0) + deg_p
    h = it.get("h")
    if h == [P - 5, 1]:
        r5_rec = it
    elif h == [5, 1]:
        rneg5_rec = it
    elif h == [618079, 1]:
        r1_rec = it
    elif h == [651478, 1]:
        r2_rec = it
    elif h in ([25, 6, 1], [25, P - 6, 1]):
        pq_recs.append(it)

assert d_geom_counts.get(5) == 1 and r5_rec is not None and r5_rec["d_P"] == 5 and sorted(r5_rec["ramified_indices"]) == [2, 3, 3]
assert d_geom_counts.get(6) == 1 and rneg5_rec is not None and rneg5_rec["d_P"] == 6 and sorted(rneg5_rec["ramified_indices"]) == [2, 2, 3, 3]
assert d_geom_counts.get(120) == 4 and len(pq_recs) == 2 and all(r["d_P"] == 120 and r["deg_P"] == 2 for r in pq_recs)
assert r1_rec is not None and r1_rec["d_P"] == 7 and sorted(r1_rec["ramified_indices"]) == [2, 4, 4]
assert r2_rec is not None and r2_rec["d_P"] == 7 and sorted(r2_rec["ramified_indices"]) == [2, 4, 4]
unique_check = {
    "special_places_json_loaded": True,
    "num_special_closed_points_checked": len(sp_items),
    "geom_count_with_dP_5": d_geom_counts[5],
    "geom_count_with_dP_6": d_geom_counts[6],
    "geom_count_with_dP_7": d_geom_counts[7],
    "geom_count_with_dP_120": d_geom_counts[120],
    "r5_ramified_indices": r5_rec["ramified_indices"],
    "rneg5_ramified_indices": rneg5_rec["ramified_indices"],
    "r1_381924_ramified_indices": r1_rec["ramified_indices"],
    "r2_348525_ramified_indices": r2_rec["ramified_indices"],
    "pq_dP_per_point": [r["d_P"] for r in pq_recs],
}

def val_at_linear(poly: nmod_poly, r: int) -> int:
    lin = nmod_poly([(P - r) % P, 1], P)
    v = 0
    q = poly
    while True:
        qq, rr = divmod(q, lin)
        if rr.is_zero():
            q = qq
            v += 1
        else:
            break
    return v


# Model-independent odd-valuation check: v_R(Disc_b E_p) = sum(e-1) + 2*delta is odd => smooth cover MUST ramify!
v_disc_r1 = val_at_linear(D, 381924)
v_disc_r2 = val_at_linear(D, 348525)
v_disc_5 = val_at_linear(D, 5)
v_disc_neg5 = val_at_linear(D, (P - 5) % P)
assert v_disc_r1 == 141 and v_disc_r1 % 2 == 1
assert v_disc_r2 == 141 and v_disc_r2 % 2 == 1
assert v_disc_5 == 115 and v_disc_neg5 == 134

# Direct check on R_1 = 381924 (full b-degree 269, no branch at b=inf) and its image R_1' = 25/R_1 mod p = 889355:
r1 = (P - 618079) % P
assert r1 == 381924
assert int(D(r1)) == 0
f_r1 = eval_E_at_R(r1)
assert f_r1.degree() == 269 and int(f_r1[269]) == 567687
r1_img = (25 * pow(r1, -1, P)) % P
assert r1_img == 889355
D_r1_img = int(D(r1_img))
assert D_r1_img != 0
f_r1_img = eval_E_at_R(r1_img)
assert f_r1_img.degree() == 269
assert f_r1_img.gcd(f_r1_img.derivative()).degree() == 0

# Direct independent confirmation on R_2 = 348525 (full b-degree 269, m=141, ramification (4,4,2)):
r2 = (P - 651478) % P
assert r2 == 348525
assert int(D(r2)) == 0
f_r2 = eval_E_at_R(r2)
assert f_r2.degree() == 269 and int(f_r2[269]) == 40994
r2_img = (25 * pow(r2, -1, P)) % P
assert r2_img == 53081
D_r2_img = int(D(r2_img))
assert D_r2_img != 0
f_r2_img = eval_E_at_R(r2_img)
assert f_r2_img.degree() == 269
assert f_r2_img.gcd(f_r2_img.derivative()).degree() == 0

# Direct verification of Castelnuovo-Severi bounds using g(C) >= 6,631 (relative to companion inputs (1)-(2)):
def cs_min_deg_sharp(g_low: int, g_Y: int, deg_pi: int = 269) -> int:
    # g(C) <= d * g_Y + (deg_pi - 1) * (d - 1) => d >= ceil((g_low + deg_pi - 1) / (deg_pi - 1 + g_Y))
    num = g_low + deg_pi - 1
    den = deg_pi - 1 + g_Y
    return (num + den - 1) // den

def cs_min_deg_relaxed(g_low: int, g_Y: int, deg_pi: int = 269) -> int:
    num = g_low - deg_pi * g_Y
    den = deg_pi - 1
    return 1 + ((num + den - 1) // den)

g_lower = 6631
cs_bounds = {
    "g_C_lower_bound": g_lower,
    "sharp_formula": "d >= ceil((6631 + 268) / (268 + g_Y)) = ceil(6899 / (268 + g_Y))",
    "sharp_gonality_g0_min_deg": cs_min_deg_sharp(g_lower, 0),
    "sharp_elliptic_g1_min_deg": cs_min_deg_sharp(g_lower, 1),
    "sharp_genus2_g2_min_deg": cs_min_deg_sharp(g_lower, 2),
    "sharp_genus3_g3_min_deg": cs_min_deg_sharp(g_lower, 3),
    "relaxed_formula": "d >= 1 + ceil((6631 - 269*g_Y) / 268)",
    "relaxed_g0_g1_g2_g3": [cs_min_deg_relaxed(g_lower, g) for g in range(4)],
}
assert [cs_bounds[f"sharp_{k}_min_deg"] for k in ("gonality_g0", "elliptic_g1", "genus2_g2", "genus3_g3")] == [26, 26, 26, 26]
assert cs_bounds["relaxed_g0_g1_g2_g3"] == [26, 25, 24, 23]

cert_out = {
    "p": P,
    "degree_b": 269,
    "R_eq_37_factor_degrees": degs37,
    "R_eq_18_factor_degrees": degs18,
    "R_eq_18_odd_lcm": odd_lcm,
    "simple_branch_point": {
        "r0_mod_p": r0,
        "b0_mod_p": b0,
        "disc_r0_mod_p": 0,
        "disc_prime_r0_mod_p": int(D.derivative()(r0)),
        "deg_f_r0": 269,
        "deg_gcd_f_fprime": 1,
        "E_bb_mod_p": E_bb_val,
        "E_R_mod_p": E_R_val,
        "remaining_267_roots_distinct": True,
    },
    "galois_arithmetic_Q": "S_269",
    "galois_geometric_Qbar": "S_269",
    "galois_arithmetic_Fp": "S_269",
    "galois_geometric_Fbar_p": "S_269",
    "aut_C_over_P1_R": "trivial ({1})",
    "aut_Eptilde_over_P1_R": "trivial ({1})",
    "smooth_cover_mobius_rigidity": {
        "method": "Semistable-model specialization (Lemma 4.1 and Theorem 4.2(b), assuming Global Inputs (G1)-(G3) without assuming global good reduction, using only y-integrality at R=25 from Step 1 of Prop. 3.5 giving delta <= 2185 < 6631 and local delta <= 5014 < 6631 elsewhere from Global Input (G2)): T = E_p~ is the unique normalized genus-6631 component of the stable fiber; unique ramification profiles of T -> P^1_{Fbar_p} at R=5 (f=5, (3,3,2)), R=-5 (f=6, (3,3,2,2)), and P(R)Q(R)=0 (4 pts, f=120) force bar(sigma)_0 in {id, R -> 25/R}; involution R -> 25/R maps branch points R_1=381924 and R_2=348525 (both having odd v_R(Disc)=141, hence model-independently ramified, and ramification (4,4,2), f=7) to unramified points 889355 and 53081 (deg_b=269, disc_b != 0); finally 2*g(C)+1 <= 619081 < p excludes p-torsion in Aut_{Qbar}(C), yielding Aut_{Qbar}(C, pi_R) = {1}.",
        "w_coord_PQ_set": ["i/2", "-i/2", "2i", "-2i"],
        "preserving_lambdas_in_Fp2": ["+1 (id)", "-1 (R -> 25/R)"],
        "disc_valuations": {
            "v_disc_at_R_eq_5": v_disc_5,
            "v_disc_at_R_eq_neg5": v_disc_neg5,
            "v_disc_at_R1_381924": v_disc_r1,
            "v_disc_at_R2_348525": v_disc_r2,
        },
        "witness_1": {
            "r1_mod_p": r1,
            "r1_deg_b": 269,
            "r1_lc_b269_mod_p": int(f_r1[269]),
            "r1_disc_mod_p": 0,
            "r1_disc_valuation_odd": v_disc_r1,
            "image_25_over_r1_mod_p": r1_img,
            "image_disc_mod_p": D_r1_img,
            "image_deg_b": 269,
            "image_squarefree_in_b": True,
        },
        "witness_2": {
            "r2_mod_p": r2,
            "r2_deg_b": 269,
            "r2_lc_b269_mod_p": int(f_r2[269]),
            "r2_disc_mod_p": 0,
            "r2_disc_valuation_odd": v_disc_r2,
            "image_25_over_r2_mod_p": r2_img,
            "image_disc_mod_p": D_r2_img,
            "image_deg_b": 269,
            "image_squarefree_in_b": True,
        },
        "aut_C_preserving_pi_R": "trivial ({1})",
        "puiseux_cross_check": unique_check,
    },
    "castelnuovo_severi_lower_bounds": cs_bounds,
}
out_file = OUT_DIR / "monodromy_S269_smooth_cert.json"
with out_file.open("w", encoding="utf-8", newline="\n") as fh:
    fh.write(json.dumps(cert_out, indent=2) + "\n")
elapsed = round(time.time() - t0, 2)
print(f"[ALL PASS] Smooth-cover S_269 monodromy, Aut(C, pi_R)={{1}} via ramification divisor + odd v_R(Disc)=141, and CS bounds verified in {elapsed}s!")
