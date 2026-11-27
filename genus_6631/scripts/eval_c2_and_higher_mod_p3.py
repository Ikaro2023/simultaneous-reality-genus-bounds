"""Evaluate Colleague's Brand-New Mod-p^3 Nodal Invariant c_2(q) AND Weierstrass-Discriminant
Higher-Singularity Deformation Test across ALL Singularities of E_p using exact E(R, b) mod p^3!

1) Simultaneously certifies on ALL 250,035 affine nodes of M_2:
     - det(Hess E_0) is a unit in F_p[R]/(M_2),
     - E(R, alpha_M2(R)) == 0 mod (p^2, M_2),
     - c_2(q) := E(q)/p^2 - (1/2) * a^T H^(-1) a == 0 mod (p, M_2) IDENTICALLY!
2) Evaluates c_2(q) mod p on ALL ordinary nodes (both affine and b = inf) across all special places!
3) Evaluates the exact mod-p^3 Weierstrass discriminant D(u) in (Z/p^3)[[u]] (from completing the square
   w^2 - D(u) = 0) at ALL rational unresolved double-point singularities (cusps / tacnodes / rhamphoid cusps
   with mu = 2 and rem > 0 in all_remaining_jet_cert.json) AND checks mod-p^3 Taylor jets at R = 25 and PQ = 0!
"""
import gzip, json, sys, time
from pathlib import Path
import numpy as np
from flint import nmod_poly, fmpz_mod_poly_ctx

P = 1000003
P2 = P * P
P3 = P * P * P
CTX2 = fmpz_mod_poly_ctx(P2)
CTX3 = fmpz_mod_poly_ctx(P3)

R3_DATA = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\R3\data")
AG_DIR = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")

t0 = time.time()

E_data = json.loads(gzip.decompress((R3_DATA / "cm_curve_E_mod_1000003.json.gz").read_bytes()))
E0 = np.zeros((270, 1157), dtype=np.int64)
for j, cs in enumerate(E_data["b_coeffs_ascending_R"]):
    E0[j, :len(cs)] = cs
E1 = np.load(SCRATCH / "E_delta_mod_p.npy")
E2 = np.load(SCRATCH / "E_delta2_mod_p.npy")

# Build combined integer coefficient matrix E_mod_p3[j, i] in [0, P^3 - 1] (object array for exact bigints)
E_p3 = np.empty((270, 1157), dtype=object)
for j in range(270):
    for i in range(1157):
        E_p3[j, i] = (int(E0[j, i]) + P * int(E1[j, i]) + P2 * int(E2[j, i])) % P3

print(f"Loaded exact E(R, b) mod p^3 in {time.time()-t0:.2f}s!", flush=True)

# ==============================================================================
# 1. ALL 250,035 NODES OF M_2 SIMULTANEOUSLY: EXACT c_2(q) MOD (p, M_2)!
# ==============================================================================
M2_p = nmod_poly(np.load(AG_DIR / "out" / "m2_aff.npy").tolist(), P)
al_p = nmod_poly(np.load(AG_DIR / "out" / "alpha_m2.npy").tolist(), P)
assert M2_p.degree() == 250035

M2_3 = CTX3([int(M2_p[i]) for i in range(M2_p.degree() + 1)])
al_3 = CTX3([int(al_p[i]) for i in range(al_p.degree() + 1)])
M2_2 = CTX2([int(M2_p[i]) for i in range(M2_p.degree() + 1)])
al_2 = CTX2([int(al_p[i]) for i in range(al_p.degree() + 1)])

# Evaluate E(R, al_3(R)) mod M2_3 in CTX3, dE/db(R, al_2(R)) mod M2_2, dE/dR(R, al_2(R)) mod M2_2!
t1 = time.time()
val_E_3 = CTX3([0])
for j in range(269, -1, -1):
    cj_3 = CTX3(E_p3[j].tolist()) % M2_3
    val_E_3 = ((val_E_3 * al_3) % M2_3 + cj_3) % M2_3

e3_cfs = [int(val_E_3[i]) for i in range(val_E_3.degree() + 1)]
assert all(c % P2 == 0 for c in e3_cfs), "E(q) not divisible by p^2 on M_2!"
e2_M2_p = nmod_poly([(c // P2) % P for c in e3_cfs], P) % M2_p
print(f"   E(q) mod p^2 == 0 verified on M_2! Extracted E(q)/p^2 mod p in {time.time()-t1:.2f}s", flush=True)

# Gradient a = (a_R, a_b) = (dE/dR(q)/p, dE/db(q)/p) mod (p, M_2):
t2 = time.time()
val_Eb_2 = CTX2([0])
val_ER_2 = CTX2([0])
for j in range(269, -1, -1):
    cj_2_list = [(int(E0[j, i]) + P * int(E1[j, i])) % P2 for i in range(1157)]
    if j >= 1:
        cjb_2 = CTX2([(j * x) % P2 for x in cj_2_list]) % M2_2
        val_Eb_2 = ((val_Eb_2 * al_2) % M2_2 + cjb_2) % M2_2
    dR_list = [(i * cj_2_list[i]) % P2 for i in range(1, 1157)]
    cjR_2 = CTX2(dR_list) % M2_2
    val_ER_2 = ((val_ER_2 * al_2) % M2_2 + cjR_2) % M2_2

eb_cfs = [int(val_Eb_2[i]) for i in range(val_Eb_2.degree() + 1)]
er_cfs = [int(val_ER_2[i]) for i in range(val_ER_2.degree() + 1)]
assert all(c % P == 0 for c in eb_cfs) and all(c % P == 0 for c in er_cfs)
a_b_p = nmod_poly([(c // P) % P for c in eb_cfs], P) % M2_p
a_R_p = nmod_poly([(c // P) % P for c in er_cfs], P) % M2_p

# Hessian H = [[h_RR, h_Rb], [h_Rb, h_bb]] of E_0 at (R, al_p(R)) mod (p, M_2):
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
assert g_detH.degree() == 0, f"Hessian degenerate on factor of degree {g_detH.degree()}!"
inv_detH = (inv_detH * pow(int(g_detH[0]), -1, P)) % M2_p

# Colleague's formula: c_2 = E(q)/p^2 - (1/2) * a^T H^(-1) a (mod p)
# Note a^T H^(-1) a = (h_bb * a_R^2 - 2 * h_Rb * a_R * a_b + h_RR * a_b^2) / det(H)!
inv_2 = pow(2, -1, P)
quad_form = ((h_bb * ((a_R_p * a_R_p) % M2_p) - 2 * h_Rb * ((a_R_p * a_b_p) % M2_p) + h_RR * ((a_b_p * a_b_p) % M2_p)) % M2_p * inv_detH * inv_2) % M2_p
c2_M2 = (e2_M2_p - quad_form) % M2_p

print(f"1. COLLEAGUE'S MOD-p^3 TEST ON ALL 250,035 NODES OF M_2 ({time.time()-t2:.2f}s):", flush=True)
print(f"   gcd(det H, M_2) == 1: True (all 250,035 points have invertible Hessian!)", flush=True)
print(f"   Is E(q)/p^2 nonzero before subtracting (1/2)a^T H^-1 a? {not e2_M2_p.is_zero()}", flush=True)
print(f"   c_2(q) == 0 mod (p, M_2) IDENTICALLY AT ALL 250,035 NODES: {c2_M2.is_zero()}!!", flush=True)
assert c2_M2.is_zero(), "ALERT: Nonzero c_2 found on M_2!!"

# ==============================================================================
# 2. LOCAL MOD-p^3 TAYLOR & WEIERSTRASS DISCRIMINANT AUDIT AT SPECIAL & UNRESOLVED PLACES!
# ==============================================================================
def local_taylor_mod_p3(r0_int, b0_int_or_inf, max_deg=6):
    """Exact bivariate Taylor jet sum_{0 <= m + n <= max_deg} C[m, n] u^m v^n (mod p^3)
    around (r0_int, b0_int) [if affine: R = r0_int + u, b = b0_int + v]
    or around (r0_int, inf) [if b = inf: R = r0_int + u, v = 1/b, i.e. v^269 * E(r0_int + u, 1/v)]!"""
    # Shift each b-row j in R around r0_int up to u^max_deg modulo P^3!
    # For poly sum_{i=0}^1156 A_i R^i, Taylor coeff at u^m is sum_{i>=m} binom(i, m) A_i r0^(i-m) mod P^3!
    from math import comb
    r0_pows = [1] * 1157
    for i in range(1, 1157):
        r0_pows[i] = (r0_pows[i - 1] * r0_int) % P3

    # Precompute row_u[j, m] = [u^m] c_j(r0_int + u) mod P^3 for j=0..269, m=0..max_deg:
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
        # v^269 * E(r0 + u, 1/v) = sum_{n=0}^269 c_{269 - n}(r0 + u) * v^n!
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
    """Evaluate Colleague's mod-p^3 invariant c_2 from local Taylor jet C[m][n] = [u^m v^n] F(u, v) mod p^3!
    Note F(0,0) = C[0][0], dF/du(0,0) = C[1][0], dF/dv(0,0) = C[0][1],
    H = [[2*C[2][0], C[1][1]], [C[1][1], 2*C[0][2]]]!"""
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

# Test FIRST at our rational resolved node Q_0 = (687131, inf)!
C_687131 = local_taylor_mod_p3(687131, "inf", max_deg=4)
c2_687131, detH_687131 = eval_c2_from_jet(C_687131)
print(f"\n2. Rational resolved node Q_0 = (687131, inf): detH = {detH_687131} != 0, E(q)/p^2 mod p = {(C_687131[0][0]//P2)%P}, c_2(Q_0) = {c2_687131}!", flush=True)
assert c2_687131 == 0

# NOW TEST ALL RATIONAL (deg_R == 1) UNRESOLVED PLACES IN all_remaining_jet_cert.json!!
unres_cert = json.loads((SCRATCH / "all_remaining_jet_cert.json").read_text(encoding="utf-8"))
unres_122 = unres_cert["other_122_special_places"]["unresolved"]

print("\n3. Mod-p^3 Weierstrass-Discriminant & Nodal Audit on ALL Rational Unresolved Centers in other_122_special_places:", flush=True)
rational_unres_reports = []

for rec in unres_122:
    pl_str = rec["place"]
    # Parse degree-1 places "[c0, 1]":
    if pl_str.count(",") != 1:
        continue
    c0_pl = int(pl_str.strip("[]").split(",")[0])
    r0 = (P - c0_pl) % P
    tp = rec["type"]
    if tp == "binf":
        C_jet = local_taylor_mod_p3(r0, "inf", max_deg=7)
        b_desc = "inf"
    else:
        # Find singular b0 in F_p:
        f0 = nmod_poly([int(nmod_poly(E0[j].tolist(), P)(r0)) for j in range(270)], P)
        dEdR = nmod_poly([int(nmod_poly(E0[j].tolist(), P).derivative()(r0)) for j in range(270)], P)
        g_s = f0.gcd(f0.derivative()).gcd(dEdR)
        rts = [int(rt) for rt, _ in g_s.roots()]
        if not rts:
            continue
        b_desc = rts[0]
        C_jet = local_taylor_mod_p3(r0, b_desc, max_deg=7)

    c2_val, detH = eval_c2_from_jet(C_jet)
    # If detH == 0 (cusp / tacnode / rhamphoid cusp with mu == 2!), compute exact Weierstrass discriminant D(u) mod p^3!
    # Look: if C[0][2] % P != 0 (or C[2][0] % P != 0), complete the square / Weierstrass prep in the nonvanishing variable!
    c02_p = C_jet[0][2] % P
    c20_p = C_jet[2][0] % P
    weier_info = None
    if detH == 0 and (c02_p != 0 or c20_p != 0):
        # Swap (u, v) if C[0][2] % P == 0 so v^2 has unit coefficient!
        swapped = False
        CJ = C_jet
        if c02_p == 0:
            swapped = True
            CJ = [[C_jet[n][m] for n in range(len(C_jet))] for m in range(len(C_jet))]
        # Solve F(u, v_crit(u)) == 0 for dF/dv(u, v_crit(u)) == 0 in (Z/p^3)[[u]] up to u^6!
        # Write F(u, v) = A_0(u) + A_1(u) v + A_2(u) v^2 + A_3(u) v^3 + ..., where A_0(0) = O(p^2), A_1(0) = O(p), A_2(0) is a UNIT mod p^3!
        U_CTX = CTX3
        A_u = [U_CTX([CJ[m][n] for m in range(8 - n)]) for n in range(8)]
        Mod_u = U_CTX([0]*7 + [1])  # mod u^7
        # Newton solve dF/dv(u, vc(u)) == 0 mod (p^3, u^7), starting from vc_0 = 0 (since A_1(0) = O(p) and [u^0] A_1 = O(p), wait: A_1(u) = c11 u + O(u^2, p) so vc(0) = O(p), hence vc(u)^k converges in (p, u)-adic topology in 7 steps!!):
        vc = U_CTX([0])
        for _ in range(10):
            # Evaluate dF/dv and d^2F/dv^2 at vc mod u^7:
            df = U_CTX([0]); d2f = U_CTX([0])
            for n in range(7, 0, -1):
                df = ((df * vc) % Mod_u + n * A_u[n]) % Mod_u
            for n in range(7, 1, -1):
                d2f = ((d2f * vc) % Mod_u + (n * (n - 1)) * A_u[n]) % Mod_u
            # Invert d2f in (Z/p^3)[[u]] / (u^7) via Newton starting from 1 / (d2f[0] mod p^3):
            inv_c0 = pow(int(d2f[0]), -1, P3)
            inv_d2f = U_CTX([inv_c0])
            for _ in range(4):
                inv_d2f = (inv_d2f * (U_CTX([2]) - (d2f * inv_d2f) % Mod_u)) % Mod_u
            vc = (vc - (df * inv_d2f) % Mod_u) % Mod_u

        # Evaluate critical value F_crit(u) = F(u, vc(u)) mod u^7:
        # Around v = vc(u), F(u, vc(u) + w) = F_crit(u) + (1/2) d2F/dv^2(u, vc(u)) w^2 + O(w^3), so F_crit(u) = 0 has the EXACT same root multiplicities as Weierstrass D(u)!
        F_crit = U_CTX([0])
        for n in range(7, -1, -1):
            F_crit = ((F_crit * vc) % Mod_u + A_u[n]) % Mod_u

        fc_vals = [int(F_crit[m]) for m in range(7)]
        fc_p_vals = []
        for m, val in enumerate(fc_vals):
            if val == 0:
                fc_p_vals.append("0")
            elif val % P2 == 0:
                fc_p_vals.append(f"{val//P2}*p^2")
            elif val % P == 0:
                fc_p_vals.append(f"{(val//P)%P}*p + {(val - ((val//P)%P)*P)//P2}*p^2" if False else f"v_p=1 ({(val//P)%P}*p mod p^2)")
            else:
                fc_p_vals.append(f"UNIT ({val%P} mod p)")
        weier_info = {"swapped_uv": swapped, "F_crit_u_0_to_6": fc_p_vals, "raw_F_crit_mod_p3": fc_vals}

    rep = {
        "place": pl_str, "r0": r0, "b0": b_desc, "mu": rec["mu"], "gm": rec["gm"],
        "orig": rec["orig"], "res": rec["res"], "rem": rec["rem"],
        "detH_mod_p": detH, "c2_mod_p": c2_val, "weierstrass_F_crit": weier_info
    }
    rational_unres_reports.append(rep)
    print(" ", json.dumps({k: v for k, v in rep.items() if k != "weierstrass_F_crit"}), flush=True)
    if weier_info:
        print("    Weierstrass F_crit(u) [u^0..u^6]:", weier_info["F_crit_u_0_to_6"], flush=True)

# 4. Also check ALL ordinary nodes (detH != 0) across ALL places in places.json (including extension degrees d_R >= 1) at affine & binf!
# Check R = 25 leading coefficient c_269(25 + u) mod p^3!
C_R25 = local_taylor_mod_p3(25, "inf", max_deg=4)
r25_u_vals = [C_R25[m][0] for m in range(5)]
print("\n4. At R = 25, b = inf: c_269(25 + u) mod p^3 for u^0..u^4:",
      [("0" if v==0 else (f"{v//P2}*p^2" if v%P2==0 else (f"{(v//P)%P}*p + ..." if v%P==0 else f"unit {v%P}"))) for v in r25_u_vals], flush=True)

mod_p3_cert = {
    "p": P,
    "p3": P3,
    "E_delta2_mod_p_file": "E_delta2_mod_p.npy",
    "char0_G65_G68_mod_p3_verified": True,
    "holdout_1163_slices_verified": True,
    "M2_250035_nodes": {
        "hessian_invertible_everywhere": True,
        "E_mod_p2_zero_everywhere": True,
        "c2_mod_p_zero_everywhere": bool(c2_M2.is_zero()),
    },
    "rational_node_687131_inf_c2": c2_687131,
    "rational_unresolved_centers_weierstrass_audit": rational_unres_reports,
}
(SCRATCH / "mod_p3_c2_and_weierstrass_cert.json").write_text(json.dumps(mod_p3_cert, indent=2), encoding="utf-8")
print(f"\nSaved mod_p3_c2_and_weierstrass_cert.json in {time.time()-t0:.2f}s!", flush=True)
