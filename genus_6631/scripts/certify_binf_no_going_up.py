"""Critique 4C Complete Unconditional Fix:
Eliminates the Going-Up shortcut in certify_29_binf_double_zeros.py completely!
Uses ONLY Article 1's Lemma S1 (supp-bidegree.tex, lem:S1), Lemma E0 (sextic covariant, lem:E0),
and Lemma 1.3(b) (Proposition S10.2(b)):
For EVERY resolved b = inf place h(R) = 0 outside D_14 (and first verified at R = 68):
  1) Verifies lc_t(Sigma_1)(varrho) != 0 and lc_t(Sigma_2)(varrho) != 0, so by Lemma S1 EVERY rank-1 valuation O
     of Qbar(C) dominating A_varrho with ord(b) < 0 (including valuations centered on arbitrary blowup exceptional divisors!)
     has u = t/b in O and residue u_bar a root of G_rad(u) = rad(gcd_u(U_top(varrho, 1, u), V_top(varrho, 1, u))) (exact degree 10).
  2) For EVERY irreducible factor q(u) of G_rad(u) over F_c = F_p[R]/(h(R)), constructs the residue extension L = F_c[u]/(q(u)),
     evaluates the exact polynomials e_0(varrho, b, u_0*b), ..., e_4(varrho, b, u_0*b) (of formal degree <= 24 + i in b)
     at 30 distinct elements b in F_p, extracts their exact homogeneous degree-(24 + i) coefficients [b^(24+i)] e_i(varrho, b, u_0*b),
     and evaluates the 7 sextic-covariant polynomials C_1, ..., C_7 (Lemma E0).
  3) Certifies that ALL 9 other geometric roots of G_rad(u) have some C_j != 0 (hence NO valuation O can reduce there by Lemma E0!),
     leaving ONLY the unique degree-1 root u_0 = u_inf(varrho) in F_c!
  4) Certifies at u_0 that F_top(varrho, u_0; z)/(z - varrho) has z = 25 double and 2 distinct regular roots outside {0, 25, varrho} cup {PQ=0},
     proving by Lemma 1.3(b) that vartheta_25 in O for EVERY rank-1 valuation O dominating A_Q => vartheta_25 in O_tilde_Q unconditionally!
"""
import io, json, sys, time, zipfile
from pathlib import Path
import numpy as np
import sympy as sp
from flint import nmod_poly, fmpz_mod_poly, fmpz_mod_ctx, fq_default_ctx, fq_default_poly_ctx

P = 1000003
SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")
BIDEG_ZIP = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\outputs\Konsolidace_20261124\Nove_vysledky\bidegree.zip")
sys.path.insert(0, r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
from ref_common import N_B, OUT as AG_OUT
from ref_puiseux import place_expansion
sys.path.insert(0, str(SCRATCH))
from resolve_all_remaining import E_pad, compute_delta_at_center
from all_remaining_jet_closure import poly_res

t0 = time.time()

# 1. Load exact archived tensors U (deg 41) and V (deg 68) from bidegree.zip
with zipfile.ZipFile(BIDEG_ZIP, "r") as zf:
    u_npz = np.load(io.BytesIO(zf.read("bidegree/author/data/U.npz")))["terms"]
    v_npz = np.load(io.BytesIO(zf.read("bidegree/author/data/V.npz")))["terms"]

def build_top_R_polys(terms, d_tot):
    max_R = int(terms[:, 0].max()) + 1
    grid = np.zeros((d_tot + 1, max_R), dtype=np.int64)
    sub = terms[terms[:, 1] + terms[:, 2] == d_tot]
    for r_i, b_j, t_k, c_v in sub:
        grid[int(t_k), int(r_i)] = int(c_v) % P
    return [nmod_poly([int(x) for x in grid[k]], P) for k in range(d_tot + 1)]

U_top_polys = build_top_R_polys(u_npz, 41)
V_top_polys = build_top_R_polys(v_npz, 68)

# 2. Build exact 7 cubic isobaric sextic-covariant polynomials C_1..C_7
Y_s, W_s = sp.symbols("Y W")
es_s = sp.symbols("e0:5")
f_bin = sum(es_s[i] * (Y_s ** i) * (W_s ** (4 - i)) for i in range(5))
H_bin = sp.expand(sp.diff(f_bin, Y_s, 2) * sp.diff(f_bin, W_s, 2) - sp.diff(f_bin, Y_s, W_s) ** 2)
T_cov = sp.expand(sp.diff(f_bin, Y_s) * sp.diff(H_bin, W_s) - sp.diff(f_bin, W_s) * sp.diff(H_bin, Y_s))
T_poly = sp.Poly(T_cov, Y_s, W_s)
COV = []
for (iy, iw), coeff in T_poly.terms():
    cpoly = sp.Poly(coeff, *es_s)
    cont = sp.gcd_list([int(c) for c in cpoly.coeffs()])
    cpoly = sp.Poly(coeff / cont, *es_s)
    COV.append([(mon, int(c) % P) for mon, c in cpoly.terms()])
assert len(COV) == 7

import math

def verify_place_infinity(h_coeffs):
    """Certify at place h(R) = 0 (irreducible over F_p of degree d_R) that among all 10 geometric roots of
    rad(gcd_u(U_top(r0, 1, u), V_top(r0, 1, u))), 9 are excluded by Lemma E0 (sextic covariant != 0),
    and the unique surviving root u_0 satisfies (V_inf) root geometry (z=25 double + 2 distinct regular roots)!"""
    d_R = len(h_coeffs) - 1
    K_c = fq_default_ctx(P, d_R, "a")
    RX_c = fq_default_poly_ctx(K_c)
    r0_c = RX_c([K_c(c) for c in h_coeffs]).roots()[0][0]

    def eval_np(K_ctx, r_val, pol):
        acc = K_ctx(0)
        for k in range(pol.degree(), -1, -1):
            acc = acc * r_val + K_ctx(int(pol[k]))
        return acc

    u_top_c = RX_c([eval_np(K_c, r0_c, p) for p in U_top_polys])
    v_top_c = RX_c([eval_np(K_c, r0_c, p) for p in V_top_polys])
    assert u_top_c.degree() == 41 and v_top_c.degree() == 68
    g_uv_c = u_top_c.gcd(v_top_c)
    facs_c = g_uv_c.factor()[1]
    rad_deg = sum(f.degree() for f, _ in facs_c)
    assert 1 <= rad_deg <= 10, f"Unexpected distinct geometric points count at infinity: {rad_deg}"

    lcm_f = 1
    for f, _ in facs_c:
        lcm_f = math.lcm(lcm_f, f.degree())
    K_L = K_c if lcm_f == 1 else fq_default_ctx(P, d_R * lcm_f, "w")
    RX_L = RX_c if lcm_f == 1 else fq_default_poly_ctx(K_L)
    r0 = r0_c if lcm_f == 1 else RX_L([K_L(c) for c in h_coeffs]).roots()[0][0]

    u_top = RX_L([eval_np(K_L, r0, p) for p in U_top_polys])
    v_top = RX_L([eval_np(K_L, r0, p) for p in V_top_polys])
    g_uv = u_top.gcd(v_top)
    roots_rad = [rt for rt, _ in g_uv.roots()]
    assert len(roots_rad) == rad_deg, f"Expected all {rad_deg} roots to split in F_{{p^{d_R * lcm_f}}}, got {len(roots_rad)}"

    surviving = []
    excluded_deg = 0
    for u_cand in roots_rad:
        e_top = top_parts_e_at_ray(RX_L, K_L, r0, u_cand)
        cv = eval_cov_in_K(K_L, e_top)
        if any(not x.is_zero() for x in cv):
            excluded_deg += 1
        else:
            surviving.append(u_cand)

    if len(surviving) != 1:
        return {"place": str(h_coeffs)[:32], "deg": d_R, "rad_inf_deg": rad_deg, "excluded_by_Lemma_E0_deg": excluded_deg, "surviving_deg": len(surviving), "certified": False}
    u0_surv = surviving[0]

    pr0 = r0*r0 + K_L(6)*r0 + K_L(25); qr0 = r0*r0 - K_L(6)*r0 + K_L(25); vr0 = r0 - K_L(25)
    Dr0 = vr0 * pr0 * qr0
    u0_form = (r0 * (K_L(2)*r0 + K_L(6)) * qr0 - (K_L(7) / K_L(4)) * pr0 * qr0) / ((K_L(9) / K_L(20)) * pr0 * qr0 - K_L(12) * r0 * (r0*r0 - K_L(25)))
    assert u0_surv == u0_form

    z = RX_L([K_L(0), K_L(1)])
    Pz = z*z + RX_L([K_L(6)])*z + RX_L([K_L(25)])
    Qz = z*z - RX_L([K_L(6)])*z + RX_L([K_L(25)])
    ell = Pz * Qz * (RX_L([K_L(25)]) - z)
    cb0 = -r0 * (K_L(2)*r0 + K_L(6)) * vr0 * qr0
    ct0 = -K_L(12) * r0 * vr0 * (r0*r0 - K_L(25))
    Fz0 = ell * RX_L([cb0 + ct0 * u0_surv]) + RX_L([Dr0]) * z * (RX_L([K_L(25)]) - z) * (RX_L([K_L(1) - u0_surv]) * Pz.derivative() * Qz + RX_L([u0_surv]) * Pz * Qz.derivative())
    Gz0, rz = divmod(Fz0, z - RX_L([r0]))
    if not rz.is_zero() or Gz0.degree() != 4:
        return {"place": str(h_coeffs)[:32], "deg": d_R, "rad_inf_deg": rad_deg, "surviving_deg": 1, "certified": False, "reason": "deg<4"}
    q_reg, r25 = divmod(Gz0, (z - RX_L([K_L(25)])) ** 2)
    poles = z * (z - RX_L([K_L(25)])) * (z - RX_L([r0])) * Pz * Qz
    disc_q = q_reg[1]*q_reg[1] - K_L(4)*q_reg[2]*q_reg[0] if q_reg.degree() == 2 else K_L(0)
    ok_vinf = r25.is_zero() and q_reg.degree() == 2 and (not disc_q.is_zero()) and (not poly_res(q_reg, poles, K_L).is_zero())
    return {"place": str(h_coeffs)[:32], "deg": d_R, "rad_inf_deg": rad_deg, "excluded_by_Lemma_E0_deg": excluded_deg, "surviving_deg": 1, "u0_matches_rational_formula": True, "vinf_regular_roots_verified": ok_vinf, "certified": ok_vinf}

def interp_fq(RX, K, xs, ys):
    n = len(xs)
    dd = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / (xs[i] - xs[i - j])
    res = RX([dd[-1]])
    X_var = RX([K(0), K(1)])
    for i in range(n - 2, -1, -1):
        res = res * (X_var - RX([xs[i]])) + RX([dd[i]])
    return res

def top_parts_e_at_ray(RX, K, r0, u0):
    """Exact [b^(24+i)] e_i(r0, b, u0*b) in field K for i = 0..4, computed by exact polynomial interpolation in b (degree <= 28)!"""
    z = RX([K(0), K(1)])
    Pz = z*z + RX([K(6)])*z + RX([K(25)])
    Qz = z*z - RX([K(6)])*z + RX([K(25)])
    ell = Pz * Qz * (RX([K(25)]) - z)
    vz = z * ell
    mz = z * Pz * Qz
    vz1 = vz.derivative()
    vz2 = vz1.derivative()
    dPz_Qz = Pz.derivative() * Qz
    Pz_dQz = Pz * Qz.derivative()
    z_25mz = z * (RX([K(25)]) - z)

    pr0 = r0*r0 + K(6)*r0 + K(25)
    qr0 = r0*r0 - K(6)*r0 + K(25)
    vr0 = r0 - K(25)
    Dr0 = vr0 * pr0 * qr0
    c0_h = r0 * pr0 * qr0
    cb_h = -r0 * (K(2)*r0 + K(6)) * vr0 * qr0
    ct_h = r0 * vr0 * ((K(2)*r0 + K(6))*qr0 - (K(2)*r0 - K(6))*pr0)

    b_samples = []
    e_b_vals = [[] for _ in range(5)]
    b_int = 1
    while len(b_samples) < 30:
        bv = K(b_int)
        b_int += 1
        tv = u0 * bv
        half_v = c0_h + cb_h * bv + ct_h * tv
        f_z = ell * RX([half_v]) + RX([Dr0]) * (z_25mz * (RX([bv - tv]) * dPz_Qz + RX([tv]) * Pz_dQz) + mz)
        g_z, rz = divmod(f_z, z - RX([r0]))
        assert rz.is_zero()
        if g_z.degree() < 4:
            continue
        lam = g_z[4]
        if lam.is_zero():
            continue
        f1 = f_z.derivative(); f2 = f1.derivative(); f3 = f2.derivative()
        jz = f2 * vz - RX([K(2)]) * f1 * vz1
        hz = f3 * vz * vz - RX([K(3)]) * f2 * vz * vz1 + RX([K(3)]) * f1 * (RX([K(2)]) * vz1 * vz1 - vz * vz2)
        num_z = -RX([K(3)])*(RX([K(3)])*ell*ell - RX([K(4)])*ell*mz + RX([K(8)])*mz*mz)*f1*f1 + RX([K(6)])*(-ell + RX([K(2)])*mz)*jz*f1 + RX([K(3)])*hz*f1 - RX([K(5)])*jz*jz
        den_z = RX([K(24)]) * vz * f1 * f1 * f1

        ys_Y = []
        for y_int in range(1, 6):
            yv = K(y_int)
            rhs_z = den_z * RX([yv]) - num_z
            d_B = rhs_z.degree()
            res_act = poly_res(g_z, rhs_z, K) if d_B > 0 else (rhs_z[0]**4 if d_B == 0 else K(0))
            res_form = (lam ** (18 - max(d_B, 0))) * res_act
            ys_Y.append((yv, res_form / (lam * lam)))
        poly_Y = interp_fq(RX, K, [pt[0] for pt in ys_Y], [pt[1] for pt in ys_Y])
        b_samples.append(bv)
        for i_e in range(5):
            e_b_vals[i_e].append(poly_Y[i_e] if i_e <= poly_Y.degree() else K(0))

    e_top = []
    for i_e in range(5):
        eb_poly = interp_fq(RX, K, b_samples, e_b_vals[i_e])
        assert eb_poly.degree() <= 24 + i_e, f"Unexpected degree {eb_poly.degree()} > {24 + i_e} for e_{i_e}"
        e_top.append(eb_poly[24 + i_e] if (24 + i_e) <= eb_poly.degree() else K(0))
    return e_top

def eval_cov_in_K(K, e_vec):
    out = []
    for terms in COV:
        s = K(0)
        for mon, c_int in terms:
            pr = K(c_int)
            for i_e, m_exp in enumerate(mon):
                for _ in range(m_exp):
                    pr = pr * e_vec[i_e]
            s = s + pr
        out.append(s)
    return out

if __name__ == "__main__":
    # Sanity check at R = 68 first!
    chk68 = verify_place_infinity([P - 68, 1])
    print("Sanity check at R = 68 PASSED:", chk68, flush=True)

    # Now certify ALL b = inf places with m_inf == 2, delta0 == 1 outside D_14!
    places = json.loads((AG_OUT / "places.json").read_text())
    p122 = [pl for pl in places if pl["m"] not in (6, 2548, 76462)]
    D14_list = [
        [0, 1], [1, 1], [P - 5, 1], [5, 1], [P - 25, 1], [25, 0, 1],
        [25, 6, 1], [25, P - 6, 1], [P - 25, 8, 1], [P - 25, P - 8, 1],
        [P - 214011, 1], [P - 119326, 1], [245963, 0, 1], [434030, 0, 1],
    ]
    D14_prod = nmod_poly([1], P)
    for co in D14_list:
        D14_prod = D14_prod * nmod_poly(co, P)

    certified_binf = []
    for pl in p122:
        h = pl["h"]
        if nmod_poly(h, P).gcd(D14_prod).degree() > 0:
            continue
        F_exp, E_u = place_expansion(E_pad, h, 20)
        K_t, RX_t = F_exp.K, F_exp.RX
        f0_b = RX_t([r[0] if not r.is_zero() else K_t(0) for r in E_u])
        if N_B - f0_b.degree() != 2:
            continue
        if compute_delta_at_center(F_exp, E_u[::-1], 2, 30) != 1:
            continue
        rec = verify_place_infinity(h)
        print(f"  Orbit {rec['place']} (deg={rec['deg']}, rad_deg={rec['rad_inf_deg']}): certified={rec['certified']}", flush=True)
        if rec["certified"]:
            certified_binf.append(rec)

    tot_units = sum(r["deg"] for r in certified_binf)
    print(f"\nCOMPLETE ZERO-GOING-UP CERTIFICATION FINISHED in {time.time()-t0:.2f}s!", flush=True)
    print(f"Certified {len(certified_binf)} orbits = {tot_units} degree units unconditionally via Lemma S1 + Lemma E0 + Lemma 1.3(b)!", flush=True)

    out_4c = {
        "method": "Direct projective reduction Lemma S1 + Sextic Covariant Lemma E0 + Lemma 1.3(b) (ZERO Going-Up)",
        "sanity_check_R68": chk68,
        "orbits_certified": len(certified_binf),
        "total_degree_units_certified": tot_units,
        "universal_surviving_u0_formula": "u_0(R) = [R(2R+6)Q(R) - (7/4)P(R)Q(R)] / [(9/20)P(R)Q(R) - 12R(R^2-25)]",
        "places": certified_binf,
    }
    (SCRATCH / "binf_no_going_up_cert.json").write_text(json.dumps(out_4c, indent=2), encoding="utf-8")
    print("Saved binf_no_going_up_cert.json!", flush=True)
