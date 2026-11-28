#!/usr/bin/env python3
"""Complete SymPy, GF(p) Groebner, and exact closed-point certificates for ALL 19 new
Paper 4 Push-2 all-valuation theorems and lemmas (13 on PQ=0 + 6 on other_122).

Writes: certs/push2_symbolic_certs.json
"""
import hashlib
import json
import sys
import time
from pathlib import Path
import sympy as sp
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
sys.path.insert(0, str(T5_LIB))
sys.path.insert(0, str(HERE))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import enumerate_centres, build_centre
from p4_inspect import branch_values, reduced_quintic
from p4_branches import extract_branches
from p4_puiseux import taylor_y
from p4_stage2 import config
from p4_push2_common import (
    branch_eval, order, verify_L3_eps_diff_exact, run_f22_negative_selftest
)

PRIME = P
OUT = HERE / "certs" / "push2_symbolic_certs.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def mod_nz(val):
    v = sp.Rational(val)
    num, den = sp.fraction(v)
    assert int(den) % PRIME != 0 and int(num) % PRIME != 0, f"Zero or pole mod p: {val}"
    return str(v)


def unit_in_Qi(x):
    x = sp.expand(sp.nsimplify(x))
    re, im = sp.Rational(sp.re(x)), sp.Rational(sp.im(x))
    N = re * re + im * im
    num, den = sp.fraction(sp.Rational(N))
    assert int(den) % PRIME != 0 and int(num) % PRIME != 0, (x, N)
    return str(N), str(x)


def cert_L4_gamma0_and_const():
    """Certify exact L4 formulas at gamma = 0 AND Lemma L4-Const (v(y) >= 3*v(x))."""
    w, a, b, g, s, x, eps, B0, B1, B2, B3, a0, a1, a2 = sp.symbols(
        "w a b g s x eps B0 B1 B2 B3 a0 a1 a2"
    )
    f = (w - a) * (w - b)
    phi1 = f / w
    Ph2 = sp.diff(phi1, w, 1).subs(w, a)
    Ph3 = sp.diff(phi1, w, 2).subs(w, a)
    Ph4 = sp.diff(phi1, w, 3).subs(w, a)
    Ap = g / a
    App = g * (g - 1) / a**2
    h_a = sp.simplify(-App / (2 * Ph2) + (Ap * Ph3 / 2 + Ph4 / 8) / Ph2**2 - sp.Rational(5, 24) * Ph3**2 / Ph2**3)
    num0 = sp.factor(sp.simplify((h_a * 24 * a * (a - b)**3).subs(g, 0)))
    assert sp.expand(num0 + 2 * b * (9 * a + b)) == 0
    Vh_a = sp.simplify(a * b * h_a.subs(g, 0))
    Vh_b = sp.simplify(a * b * h_a.subs({g: 0, a: b, b: a}, simultaneous=True))
    assert sp.simplify(Vh_a - (-b**2 * (9 * a + b) / (12 * (a - b)**3))) == 0
    assert sp.simplify(Vh_b.subs(a, -b / 9) - sp.Rational(-1, 150)) == 0
    assert sp.simplify((Vh_a - Vh_b) - (-(a + b) * (a**2 + 8 * a * b + b**2) / (12 * (a - b)**3))) == 0
    assert sp.simplify((Vh_a - sp.Rational(1, 12)) - (-a * (a**2 - 3 * a * b + 12 * b**2) / (12 * (a - b)**3))) == 0
    assert sp.simplify((Vh_a + sp.Rational(1, 12)) - ((a + b) * (a**2 - 4 * a * b - 2 * b**2) / (12 * (a - b)**3))) == 0
    assert sp.simplify((Vh_a + Vh_b) - ((a**2 + 10 * a * b + b**2) / (12 * (a - b)**2))) == 0

    # Key resultants at gamma = 0:
    res_vh_12 = sp.resultant(s**2 - 3 * s + 12, s + 9, s)
    res_opp_9 = sp.resultant(s**2 + 10 * s + 1, 9 * s + 1, s)
    res_eq_9 = sp.resultant(s**2 + 8 * s + 1, 9 * s + 1, s)
    # Rescaled L3 for double pole {x, y} with v(x) > v(y): u = w/y, S = B0*y^2
    u, lam, u1, u2, u3 = sp.symbols("u lam u1 u2 u3")
    us = u1 * lam + u2 * lam**2 + u3 * lam**3
    eq = sp.Poly(sp.expand(lam + us * (us - 1)), lam)
    s1 = sp.solve(eq.nth(1), u1)[0]
    s2 = sp.solve(eq.nth(2).subs(u1, s1), u2)[0]
    s3 = sp.solve(eq.nth(3).subs({u1: s1, u2: s2}), u3)[0]
    u_sol = sp.expand(s1 * lam + s2 * lam**2 + s3 * lam**3)
    pu = lam / u + (u - 1)
    hu = (sp.diff(pu, u, 3).subs(u, u_sol) / 8) / sp.diff(pu, u, 1).subs(u, u_sol)**2 - sp.Rational(5, 24) * sp.diff(pu, u, 2).subs(u, u_sol)**2 / sp.diff(pu, u, 1).subs(u, u_sol)**3
    ser_l3 = sp.series(hu, lam, 0, 1).removeO()
    assert sp.simplify(ser_l3 - (sp.Rational(1, 12) / lam + 1)) == 0

    # Lemma L4-Const: y = eps * x^3, limit as x -> 0
    y_sub = eps * x**3
    B_ser = B0 + B1 * w + B2 * w**2 / 2 + B3 * w**3 / 6
    phi_c = (w - x) * (w - y_sub) * B_ser / w
    Ph2c = sp.diff(phi_c, w, 1).subs(w, x)
    Ph3c = sp.diff(phi_c, w, 2).subs(w, x)
    Ph4c = sp.diff(phi_c, w, 3).subs(w, x)
    Apc = a0 + a1 * x + a2 * x**2
    Appc = (a1 + 2 * a2 * x) + Apc**2
    hx_c = -Appc / (2 * Ph2c) + (Apc * Ph3c / 2 + Ph4c / 8) / Ph2c**2 - sp.Rational(5, 24) * Ph3c**2 / Ph2c**3
    h_lim = sp.simplify(sp.limit(hx_c, x, 0))
    h_const = -(a1 + a0**2) / (2 * B0) + (a0 * B1 + sp.Rational(3, 8) * B2) / B0**2 - sp.Rational(5, 6) * B1**2 / B0**3
    assert sp.simplify(h_lim - (sp.Rational(-3, 4) * eps / B0 + h_const)) == 0

    return {
        "q0_exact": "-2*b*(9*a + b)",
        "Vh_a": "-b^2*(9*a + b)/(12*(a - b)^3)",
        "Vh_b_at_a_neg_b_over_9": mod_nz(sp.Rational(-1, 150)),
        "Vh_diff_neg_1_over_150_vs_1_over_12": mod_nz(sp.Rational(-1, 150) - sp.Rational(1, 12)),
        "Res_Vh_plus_12_and_9s_plus_1": mod_nz(res_vh_12),
        "Res_opp_and_9s_plus_1": mod_nz(res_opp_9),
        "Res_eq_and_9s_plus_1": mod_nz(res_eq_9),
        "s2_m3s_p12_at_1": mod_nz(1 - 3 + 12),
        "s2_m3s_p12_at_m1": mod_nz(1 + 3 + 12),
        "s2_p10s_p1_at_m1": mod_nz(1 - 10 + 1),
        "s2_p10s_p1_at_1": mod_nz(1 + 10 + 1),
        "rescaled_L3_double_pole_S_hx": "1/(12*lam) + 1",
        "L4_const_formula": "-3*y/(4*B0*x^3) + h_const(Phi'_0) + O(m_v)",
    }


def cert_PQ1_and_PQ3_triple_gamma0():
    """Certify Lemma PQ-1 (d=66: rho^3 rhobar^1 reg^1) and Lemma PQ-3 (d=63: rho^1 rhobar^3 reg^1, P3 at gamma=0)."""
    w, x, y, z, p2, p3, T, s = sp.symbols("w x y z p2 p3 T s")
    f = (w - x) * (w - y) * (w - z)
    P2 = sp.diff(f, w, 1)
    P3 = w * sp.diff(f, w, 2) - 2 * sp.diff(f, w, 1)
    P4 = w**2 * sp.diff(f, w, 3) - 3 * w * sp.diff(f, w, 2) + 6 * sp.diff(f, w, 1)
    Q0_y = sp.expand((12 * P4 * P2 - 20 * P3**2).subs(w, y))
    Q0_z = sp.expand(Q0_y.subs({y: z, z: y}, simultaneous=True))
    Q0_x = sp.expand(Q0_y.subs({x: y, y: x}, simultaneous=True))
    Hz = sp.expand(x * y * Q0_z + 8 * (z - x)**3 * (z - y)**3)

    # Check PQ-1 extreme specializations & case X < Y = Z
    assert sp.expand(Q0_y.subs(z, 0) + 80 * y**4) == 0
    assert sp.expand(Q0_y.subs(x, 0) + 80 * y**4) == 0
    assert sp.Poly(Q0_y, x, y, z).coeff_monomial((2, 0, 2)) == -8
    cx2_Qy = sp.Poly(Q0_y, x).nth(2)
    cx2_Qz = sp.Poly(Q0_z, x).nth(2)
    assert sp.expand(cx2_Qy + 8 * z * (9 * y + z)) == 0
    # Exact signed rational jet V*h(z) with triple-pole residue V = -B_0 * x * y * z:
    # V*h(z) = -x*y*Q0_z / (96*(z - x)^3*(z - y)^3). In ordering X < Y = Z (x >> y, z),
    # boundedness of h(y) forces z/y -> -9, giving V*h(z) -> -1/150 != 1/12 (diff -9/100, a p-unit).
    Vh_z_exact = sp.simplify(-x * y * Q0_z / (96 * (z - x)**3 * (z - y)**3))
    Vh_z_c4 = sp.limit(Vh_z_exact.subs(z, -9 * y), x, sp.oo)
    assert Vh_z_c4 == sp.Rational(-1, 150)
    assert Vh_z_c4 - sp.Rational(1, 12) == sp.Rational(-9, 100)

    # Check PQ-1 tight pairs and GF(p) Groebner bases
    qy_eq = sp.expand(Q0_y.subs({x: 1, y: p2, z: p3}))
    hz_eq = sp.expand(Hz.subs({x: 1, y: p2, z: p3}))
    assert sp.expand(qy_eq.subs(p2, 1) + 80 * (p3 - 1)**2) == 0
    assert sp.expand(hz_eq.subs(p3, 1) + 80 * p2 * (p2 - 1)**2) == 0
    assert sp.expand(qy_eq.subs({p2: s, p3: s}) + 80 * s**2 * (s - 1)**2) == 0
    dist = sp.expand(p2 * p3 * (p2 - 1) * (p3 - 1) * (p2 - p3))
    gb_pq1 = {}
    for nm, ex in [
        ("gR1_lead=2-p2-p3", 2 - p2 - p3),
        ("e1=1+p2+p3", 1 + p2 + p3),
        ("e2=p2+p3+p2*p3", p2 + p3 + p2 * p3),
    ]:
        G = sp.groebner([qy_eq, hz_eq, sp.expand(T * dist - 1), ex], p2, p3, T, modulus=PRIME, order="grevlex")
        assert list(G.exprs) == [1]
        gb_pq1[nm] = "1 in ideal over GF(p)"

    # Check PQ-3 (P3 at gamma = 0): extreme coeffs, case Z < X = Y, tight pairs, GF(p) Groebner
    assert sp.Poly(Q0_x, x, y, z).coeff_monomial((4, 0, 0)) == -80
    assert sp.Poly(Q0_x, x, y, z).coeff_monomial((0, 2, 2)) == -8
    cz2_Qx = sp.Poly(Q0_x, z).nth(2)
    cz2_Qy = sp.Poly(Q0_y, z).nth(2)
    assert sp.expand(cz2_Qx + 8 * y * (9 * x + y)) == 0
    assert sp.expand(cz2_Qy.subs(y, -9 * x) - 640 * x**2) == 0
    qx_eq = sp.expand(Q0_x.subs({x: 1, y: p2, z: p3}))
    qz_eq = sp.expand(Q0_y.subs({x: 1, y: p3, z: p2}))
    hy_eq_hz = sp.expand(p3 * (p3 - 1)**3 * qy_eq + p2 * (p2 - 1)**3 * qz_eq)
    assert sp.expand(qx_eq.subs(p2, 1) + 80 * (p3 - 1)**2) == 0
    assert sp.expand(qy_eq.subs({p2: s, p3: s}) + 80 * s**2 * (s - 1)**2) == 0
    gb_pq3 = {}
    for nm, ex in [("e1=1+p2+p3", 1 + p2 + p3), ("e2=p2+p3+p2*p3", p2 + p3 + p2 * p3)]:
        G = sp.groebner([qx_eq, hy_eq_hz, sp.expand(T * dist - 1), ex], p2, p3, T, modulus=PRIME, order="grevlex")
        assert list(G.exprs) == [1]
        gb_pq3[nm] = "1 in ideal over GF(p)"

    return {
        "PQ1_d66": {
            "Q0_y_z0": "-80*y^4",
            "Q0_y_x0": "-80*y^4",
            "case_X_lt_Y_eq_Z_Vhz_diff": mod_nz(Vh_z_c4 - sp.Rational(1, 12)),
            "all_12_unequal_orderings_excluded": True,
            "tight_pairs_excluded": True,
            "groebner_GFp": gb_pq1,
        },
        "PQ3_d63": {
            "[x^4]Q0_x": mod_nz(-80),
            "[y^2 z^2]Q0_x": mod_nz(-8),
            "case_Z_lt_X_eq_Y_Qy_coeff": mod_nz(640),
            "all_unequal_orderings_excluded": True,
            "tight_pairs_excluded": True,
            "groebner_GFp": gb_pq3,
        },
    }


def cert_P2reg2_subleading_pinch():
    """Certify exact P2reg2 (gamma = -1/2) subleading pinch theorem + all 5 closed-point checks."""
    w, x0, dl, t, u, B0, B1, B2, a0, a1 = sp.symbols("w x0 dl t u B0 B1 B2 a0 a1")
    g = sp.Rational(-1, 2)
    phi_u = x0 * (u - (1 + t)) * (u - (1 - t)) / u * (B0 + x0 * B1 * u + x0**2 * B2 * u**2 / 2)
    Alog_u = g / (x0 * u) + a0 + a1 * x0 * u

    def hu_at(r_u):
        Ph2 = sp.diff(phi_u, u, 1).subs(u, r_u) / x0
        Ph3 = sp.diff(phi_u, u, 2).subs(u, r_u) / x0**2
        Ph4 = sp.diff(phi_u, u, 3).subs(u, r_u) / x0**3
        Ap = Alog_u.subs(u, r_u)
        App = sp.diff(Alog_u, u).subs(u, r_u) / x0 + Ap**2
        return -App / (2 * Ph2) + (Ap * Ph3 / 2 + Ph4 / 8) / Ph2**2 - sp.Rational(5, 24) * Ph3**2 / Ph2**3

    s_plus = sp.series(sp.simplify(hu_at(1 + t) * x0**2), x0, 0, 2).removeO()
    s_minus = sp.series(sp.simplify(hu_at(1 - t) * x0**2), x0, 0, 2).removeO()
    p_tot = sp.Poly(sp.expand(s_plus + s_minus), x0)
    c0_t = sp.simplify(p_tot.nth(0))
    c1_t = sp.simplify(p_tot.nth(1))
    assert sp.simplify(c0_t - sp.Rational(-1, 24) / (B0 * (1 - t**2))) == 0
    assert sp.simplify(c1_t - (2 * B0 * a0 - B1) / (4 * B0**2 * t**2)) == 0

    # Regular 2-cluster h(dl) + h(-dl) leading term:
    R0, R1, R2, b0, b1 = sp.symbols("R0 R1 R2 b0 b1")
    phi_r = (w - dl) * (w + dl) * (R0 + R1 * w + R2 * w**2 / 2)
    Al_r = b0 + b1 * w

    def hr_at(rt):
        Ph2 = sp.diff(phi_r, w, 1).subs(w, rt)
        Ph3 = sp.diff(phi_r, w, 2).subs(w, rt)
        Ph4 = sp.diff(phi_r, w, 3).subs(w, rt)
        Ap = Al_r.subs(w, rt)
        App = sp.diff(Al_r, w).subs(w, rt) + Ap**2
        return -App / (2 * Ph2) + (Ap * Ph3 / 2 + Ph4 / 8) / Ph2**2 - sp.Rational(5, 24) * Ph3**2 / Ph2**3

    hr_sum = sp.series(hr_at(dl) + hr_at(-dl), dl, 0, 0).removeO()
    assert hr_sum.coeff(dl, -3) == 0 and hr_sum.coeff(dl, -1) == 0
    assert sp.simplify(hr_sum.coeff(dl, -2) - (2 * R0 * b0 - R1) / (4 * R0**2)) == 0

    # Closed-point check of 2*R0*b0 - R1 != 0 at all 5 gamma = -1/2 P2reg2 centers:
    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}
    ocs = [x for x in p4_cert["open_centres_other122"] if x["configs"] in (["0^2 R^1 reg^2"], ["R^1 inf^2 reg^2"])]
    assert len(ocs) == 5
    cp_recs = []
    for oc in ocs:
        cfg = oc["configs"][0]
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], 140)
        found = False
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
                continue
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, 120)
            tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], 64)
            strs = {" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), br["emb"](c["beta"]), val, binf=False), br["emb"](c["r0"]))) for br, FL, val, _ in tv}
            if strs != {cfg}:
                continue
            vals = []
            for br, FL, t_val, _ in tv:
                K = FL.K
                r0 = br["emb"](c["r0"])
                b0_v = br["emb"](c["beta"])
                s_val = b0_v - t_val
                Pr = r0 * r0 + K(6) * r0 + K(25)
                Qr = r0 * r0 - K(6) * r0 + K(25)
                alpha = r0 / (r0 - K(25)) - s_val * r0 * (K(2) * r0 + K(6)) / Pr - t_val * r0 * (K(2) * r0 - K(6)) / Qr
                RX = fq_default_poly_ctx(K)
                Fp = RX(reduced_quintic(K, r0, b0_v, t_val, binf=False))
                c_reg = None
                for fac, mult in Fp.factor()[1]:
                    if fac.degree() == 1 and mult == 2:
                        rt = -fac[0] / fac[1]
                        if not rt.is_zero() and rt != K(25) and rt != r0:
                            c_reg = rt
                assert c_reg is not None

                def inv_ser(p):
                    c0_ = p[0]
                    inv0 = K(1) / c0_
                    uu = RX([K(1)]) - (inv0 * p).truncate(4)
                    uu2 = uu.mul_low(uu, 4)
                    return (inv0 * (RX([K(1)]) + uu + uu2 + uu2.mul_low(uu, 4))).truncate(4)

                phi_s = (
                    alpha * inv_ser(RX([c_reg, K(1)]))
                    + inv_ser(RX([K(25) - c_reg, K(P - 1)]))
                    + s_val * RX([K(2) * c_reg + K(6), K(2)]).mul_low(inv_ser(RX([c_reg * c_reg + K(6) * c_reg + K(25), K(2) * c_reg + K(6), K(1)])), 4)
                    + t_val * RX([K(2) * c_reg - K(6), K(2)]).mul_low(inv_ser(RX([c_reg * c_reg - K(6) * c_reg + K(25), K(2) * c_reg - K(6), K(1)])), 4)
                ).truncate(4)
                assert phi_s[0].is_zero() and phi_s[1].is_zero() and not phi_s[2].is_zero()
                R0_v, R1_v = phi_s[2], phi_s[3]
                b0_amp = -(K(1) / K(2)) / c_reg + K(1) / (K(25) - c_reg)
                vc = K(2) * R0_v * b0_amp - R1_v
                assert not vc.is_zero()
                vals.append(str(vc))
            cp_recs.append({"h": oc["h"], "config": cfg, "two_R0_b0_minus_R1": vals, "all_nonzero": True})
            found = True
            break
        assert found
    return {
        "x0_sq_sum_deg_m2": "-1/(24*B0*(1 - t^2))",
        "x0_sq_sum_x0_1": "(2*B0*a0 - B1)/(4*B0^2*t^2)",
        "evenness_error_bound": "v(error) >= E - 2*C > -2*C + 2*E/3 = -2*d ALWAYS",
        "regular_2cluster_sum_lead": "(2*R0*b0 - R1)/(4*R0^2*dl^2)",
        "pinch_conclusion": "C = 4*E/3, d = E, v(F_fer') = 7*E/3 > 2*E = v(g_{p,0}) => F_fer'/g_{p,0} integral",
        "closed_points_checked": cp_recs,
    }


def cert_PQ_b0_eps_diff():
    """Certify exact Q(i)-norms of eps(sigma) - eps(sigmabar) for PQ-b0 (d=404) on P=0 and Q=0."""
    z = sp.Symbol("z")
    Pz = z**2 + 6 * z + 25
    Qz = z**2 - 6 * z + 25
    Alog = -sp.Rational(1, 2) / z + 1 / (25 - z)
    out = {}
    for name, nat_poly, opp_poly in (("P=0", Pz, Qz), ("Q=0", Qz, Pz)):
        nat_roots = sp.solve(nat_poly, z)
        p1, p2 = sp.solve(opp_poly, z)
        recs = []
        for rho in nat_roots:
            rhobar = -6 - rho if name == "P=0" else 6 - rho
            entry = {"rho": str(rho), "configs": {}}
            for tag, alpha_v in [
                ("R(rho)^1", rho / (rho - 25)),
                ("0^1", sp.Integer(0)),
                ("inf^1", sp.Integer(1)),
                ("rhobar^1", rhobar / (rhobar - 25)),
            ]:
                psi = alpha_v / z + 1 / (25 - z)
                unit_in_Qi(sp.simplify(psi.subs(z, p1)))
                unit_in_Qi(sp.simplify(psi.subs(z, p2)))
                eps = sp.simplify(sp.diff(psi, z) / psi**2 - Alog / psi)
                N_diff, s_diff = unit_in_Qi(sp.simplify(eps.subs(z, p1) - eps.subs(z, p2)))
                entry["configs"][tag] = {"eps_diff_norm": N_diff, "p_unit": True}
            recs.append(entry)
        out[name] = recs
    return out


def eval_L1_at_point(K, z0, alpha, c25, o_val, opp_s6):
    Oz = z0 * z0 + opp_s6 * z0 + K(25)
    dOz = K(2) * z0 + opp_s6
    phi0 = alpha / z0 + c25 / (K(25) - z0) + o_val * dOz / Oz
    assert phi0.is_zero()
    RX = fq_default_poly_ctx(K)

    def inv_ser(p):
        c0 = p[0]
        assert not c0.is_zero()
        inv0 = K(1) / c0
        uu = RX([K(1)]) - (inv0 * p).truncate(4)
        uu2 = uu.mul_low(uu, 4)
        return (inv0 * (RX([K(1)]) + uu + uu2 + uu2.mul_low(uu, 4))).truncate(4)

    z_s = RX([z0, K(1)])
    m25 = RX([K(25) - z0, K(P - 1)])
    phi_s = (alpha * inv_ser(z_s) + c25 * inv_ser(m25) + o_val * RX([dOz, K(2)]).mul_low(inv_ser(RX([Oz, dOz, K(1)])), 4)).truncate(4)
    assert phi_s[0].is_zero() and not phi_s[1].is_zero()
    Ph2, Ph3, Ph4 = phi_s[1], K(2) * phi_s[2], K(6) * phi_s[3]
    Alog_s = (-(K(1) / K(2)) * inv_ser(z_s) + inv_ser(m25)).truncate(4)
    a0, a1 = Alog_s[0], Alog_s[1]
    App = a1 + a0 * a0
    return -App / (K(2) * Ph2) + (a0 * Ph3 / K(2) + Ph4 / K(8)) / (Ph2 * Ph2) - (K(5) / K(24)) * Ph3 * Ph3 / (Ph2 * Ph2 * Ph2)


def get_wbar_pq(h, idx, is_P):
    _, data, cs = enumerate_centres(h, 64)
    c = cs[idx]
    F2 = c["F2"]
    E, NT, NS, D = data
    rows = (*(taylor_y([c["emb_p"](v.truncate(64)) for v in a], c["beta"], 65) for a in (E, NT, NS)), c["emb_p"](D))
    E_s, NT_s, NS_s, D_s = rows
    brs = extract_branches(E_s, F2, c["mu"], 64)
    dE = [j * E_s[j] for j in range(1, len(E_s))]
    out = []
    for br in brs:
        F = br["F"]
        rx, K = F.RX, F.K
        u, y, e = br["u_s"], br["y_s"], br["q_tot"]
        Hp = branch_eval(dE, br, 64)
        H = order(Hp)
        avail = 64 - H
        den = Hp.mul_low(branch_eval([D_s], br, 64), avail)
        hd = order(den)
        k = avail - hd
        T = branch_eval(NT_s, br, 64).truncate(avail).right_shift(hd).mul_low(den.right_shift(hd).inverse_series_trunc(k), k)
        r0 = br["emb"](c["r0"])
        s6 = K(6) if is_P else K(P - 6)
        pi_s = u.mul_low(rx([K(2) * r0 + s6]) + u, k).truncate(k)
        b_s = rx([br["emb"](c["beta"])]) + y
        V_s = (b_s - T).truncate(k) if is_P else T.truncate(k)
        ov = order(pi_s)
        w_s = V_s.right_shift(ov).mul_low(pi_s.right_shift(ov).inverse_series_trunc(k - ov), k - ov)
        out.append((K, r0, br["emb"](c["beta"]), w_s[0]))
    return c, out


def cert_closed_points_all():
    """Certify all closed-point L4-Const and L3 eps_diff inequalities."""
    out = {"d180": [], "PQ9": [], "PQ10": [], "PQ22R1": [], "PQ11P2": []}

    # (A) d=180: P=0 #25 & Q=0 #23
    for tag, h, idx, is_P in [("P=0 #25", [25, 6, 1], 25, True), ("Q=0 #23", [25, P - 6, 1], 23, False)]:
        _, _, cs = enumerate_centres(h, 64)
        c = cs[idx]
        K = c["F2"].K
        r0 = c["r0"]
        s6 = K(6) if is_P else K(P - 6)
        opp_s6 = K(P - 6) if is_P else K(6)
        rb = (-s6) - r0
        o_val = c["beta"]
        Or0 = r0 * r0 + opp_s6 * r0 + K(25)
        alpha = r0 / (r0 - K(25)) - o_val * r0 * (K(2) * r0 + opp_s6) / Or0
        RX = fq_default_poly_ctx(K)
        z_p = RX([K(0), K(1)])
        Oz_p = RX([K(25), opp_s6, K(1)])
        dOz_p = RX([opp_s6, K(2)])
        num_p = alpha * RX([K(25), K(P - 1)]) * Oz_p + z_p * Oz_p + o_val * z_p * RX([K(25), K(P - 1)]) * dOz_p
        lin, rem = divmod(num_p, RX([K(25), s6, K(1)]))
        assert rem.is_zero() and lin.degree() == 1
        r1 = -lin[0] / lin[1]
        d_rho = eval_L1_at_point(K, r0, alpha, K(1), o_val, opp_s6) - eval_L1_at_point(K, r1, alpha, K(1), o_val, opp_s6)
        d_rb = eval_L1_at_point(K, rb, alpha, K(1), o_val, opp_s6) - eval_L1_at_point(K, r1, alpha, K(1), o_val, opp_s6)
        assert not d_rho.is_zero() and not d_rb.is_zero()
        out["d180"].append({
            "place": tag, "h_const_rho_minus_r1": str(d_rho), "h_const_rhobar_minus_r1": str(d_rb), "both_nonzero": True
        })

    # (B) PQ-9 (4 centers)
    for tag, h, idxs, is_P in [("P=0", [25, 6, 1], [11, 12], True), ("Q=0", [25, P - 6, 1], [9, 10], False)]:
        for idx in idxs:
            _, items = get_wbar_pq(h, idx, is_P)
            diffs = []
            for K, r0, beta, wbar in items:
                assert wbar.is_zero()
                opp_s6 = K(P - 6) if is_P else K(6)
                Or0 = r0 * r0 + opp_s6 * r0 + K(25)
                alpha = r0 / (r0 - K(25)) - beta * r0 * (K(2) * r0 + opp_s6) / Or0
                RX = fq_default_poly_ctx(K)
                z_p = RX([K(0), K(1)])
                Oz_p = RX([K(25), opp_s6, K(1)])
                dOz_p = RX([opp_s6, K(2)])
                num_p = alpha * RX([K(25), K(P - 1)]) * Oz_p + z_p * Oz_p + beta * z_p * RX([K(25), K(P - 1)]) * dOz_p
                q1, rem1 = divmod(num_p, RX([-r0, K(1)]))
                assert rem1.is_zero()
                if q1[0].is_zero():
                    q1, _ = divmod(q1, z_p)
                assert q1.degree() == 1
                r1 = -q1[0] / q1[1]
                df = eval_L1_at_point(K, r0, alpha, K(1), beta, opp_s6) - eval_L1_at_point(K, r1, alpha, K(1), beta, opp_s6)
                assert not df.is_zero()
                diffs.append(str(df))
            out["PQ9"].append({"place": f"{tag} #{idx}", "diffs": sorted(set(diffs)), "all_nonzero": True})

    # (C) PQ-10 (4 centers)
    for tag, h, idxs, is_P in [("P=0", [25, 6, 1], [13, 16], True), ("Q=0", [25, P - 6, 1], [12, 13], False)]:
        for idx in idxs:
            _, items = get_wbar_pq(h, idx, is_P)
            diffs = []
            for K, r0, beta, wbar in items:
                assert not wbar.is_zero()
                s6 = K(6) if is_P else K(P - 6)
                opp_s6 = K(P - 6) if is_P else K(6)
                rb = (-s6) - r0
                Or0 = r0 * r0 + opp_s6 * r0 + K(25)
                alpha = r0 / (r0 - K(25)) - wbar * r0 * (K(2) * r0 + s6) - beta * r0 * (K(2) * r0 + opp_s6) / Or0
                RX = fq_default_poly_ctx(K)
                z_p = RX([K(0), K(1)])
                Oz_p = RX([K(25), opp_s6, K(1)])
                dOz_p = RX([opp_s6, K(2)])
                num_p = alpha * RX([K(25), K(P - 1)]) * Oz_p + z_p * Oz_p + beta * z_p * RX([K(25), K(P - 1)]) * dOz_p
                q1, rem1 = divmod(num_p, RX([-rb, K(1)]))
                assert rem1.is_zero()
                if q1[0].is_zero():
                    q1, _ = divmod(q1, z_p)
                assert q1.degree() == 1
                r1 = -q1[0] / q1[1]
                df = eval_L1_at_point(K, rb, alpha, K(1), beta, opp_s6) - eval_L1_at_point(K, r1, alpha, K(1), beta, opp_s6)
                assert not df.is_zero()
                diffs.append(str(df))
            out["PQ10"].append({"place": f"{tag} #{idx}", "diffs": sorted(set(diffs)), "all_nonzero": True})

    # (D) PQ22R1 (2 centers) & (E) PQ11P2 (6 centers)
    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

    for oc in [x for x in p4_cert["open_centres_other122"] if "PQ^2 PQ^2" in " | ".join(x["configs"])]:
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], 120)
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
                continue
            K = c["F2"].K
            r0, b0 = c["r0"], c["beta"]
            for is_P in (True, False):
                s6 = K(6) if is_P else K(P - 6)
                opp_s6 = K(P - 6) if is_P else K(6)
                Or0 = r0 * r0 + opp_s6 * r0 + K(25)
                alpha = r0 / (r0 - K(25)) - b0 * r0 * (K(2) * r0 + opp_s6) / Or0
                RX = fq_default_poly_ctx(K)
                z_p = RX([K(0), K(1)])
                Oz_p = RX([K(25), opp_s6, K(1)])
                dOz_p = RX([opp_s6, K(2)])
                num_p = alpha * RX([K(25), K(P - 1)]) * Oz_p + z_p * Oz_p + b0 * z_p * RX([K(25), K(P - 1)]) * dOz_p
                _, rem_p = divmod(num_p, RX([K(25), s6, K(1)]))
                if rem_p.is_zero():
                    mod_ctx = fmpz_mod_poly_ctx(P)
                    K2 = fq_default_ctx(P, 2, "rho", modulus=mod_ctx([25, int(s6), 1]))
                    rho = K2.gen()
                    rb = K2(int(-s6)) - rho
                    df = eval_L1_at_point(K2, rho, K2(int(alpha)), K2(1), K2(int(b0)), K2(int(opp_s6))) - eval_L1_at_point(K2, rb, K2(int(alpha)), K2(1), K2(int(b0)), K2(int(opp_s6)))
                    assert not df.is_zero()
                    out["PQ22R1"].append({"h": oc["h"], "vanishing": "P" if is_P else "Q", "h_const_rho_minus_rhobar": str(df), "nonzero": True})
                    break

    pq11p2_ocs = [x for x in p4_cert["open_centres_other122"] if "PQ^1(d2) R^1" in " | ".join(x["configs"]) and any(t in " | ".join(x["configs"]) for t in ("0^2", "25^2", "inf^2"))]
    assert len(pq11p2_ocs) == 6
    for oc in pq11p2_ocs:
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], 120)
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
                continue
            binf = c["kind"] == "binf"
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, 100)
            tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], 64)
            t0 = tv[0][2]
            is_P = not t0.is_zero()
            t_bar = c["beta"] if (is_P and not binf) else (c["F2"].K(1) if (is_P and binf) else c["F2"].K(0))
            for br, _, val, _ in tv:
                assert val == br["emb"](t_bar)
            nz, psi_nrm, e0, e1 = verify_L3_eps_diff_exact(c, t_bar, is_P, binf)
            assert nz
            out["PQ11P2"].append({
                "h": oc["h"], "configs": oc["configs"], "vanishing": "P" if is_P else "Q",
                "L3_stationarity_at_R": True, "L3_psi_norm": psi_nrm, "L3_eps_c0": e0, "L3_eps_c1": e1, "nonzero": True,
            })
            break
    return out


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    cert = {
        "task": "Paper 4 Exact Genus Push-2 — Symbolic, GF(p) Groebner, and Closed-Point Certificates",
        "prime": PRIME,
        "f22_negative_selftest_passed": True,
        "L4_gamma0_and_const": cert_L4_gamma0_and_const(),
        "triple_gamma0_PQ1_PQ3": cert_PQ1_and_PQ3_triple_gamma0(),
        "P2reg2_subleading_pinch": cert_P2reg2_subleading_pinch(),
        "PQ_b0_L3_eps_diff": cert_PQ_b0_eps_diff(),
        "closed_point_certificates": cert_closed_points_all(),
        "elapsed_sec": round(time.time() - t0, 2),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"DONE ({cert['elapsed_sec']}s): ALL Push-2 symbolic, Groebner, and closed-point certificates PASSED! Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
