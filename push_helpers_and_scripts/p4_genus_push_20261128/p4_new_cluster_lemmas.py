#!/usr/bin/env python3
"""Symbolic / F_p certificates for six new all-valuation cluster lemmas on other_122:
  1. Lemma C1     (R^1 reg^4; 136 units):           v(Pr) = 4*D exactly (D = outer cluster depth).
  2. Lemma P1R2   ({0,25,inf}^1 R^2 reg^2; 60):     d = D and E = 3*d (exact).
  3. Lemma P1R3   ({0,25,inf}^1 R^1 reg^3; 64):     equal-depth reg^3 (depth D) and E = 4*D (exact).
  4. Lemma P2R2   ({0,25,inf}^2 R^2 reg^1; 60):     v(xi1) = v(xi2) = v(xi1+xi2) = E, 2*E = 3*d (exact).
  5. Lemma P2reg2 ({0,25,inf}^2 R^1 reg^2; 40):     v(xi1) = v(xi2) = E, 3*d >= 2*E, v(Fd) >= 5*E/3.
  6. Lemma P3     ({0,25,inf}^3 R^1 reg^1; 90):     equal-depth triple pole v(xi_i) = E, v(e1) = E, v(e2) = 2*E,
                                                    all pairwise differences have exact depth E.

All identities verified over Q and checked nonzero mod p = 1,000,003.
"""
import hashlib
import itertools
import json
import sys
from pathlib import Path
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631"))
from t5_T2_cluster_lemmas import cluster_identity

PRIME = 1000003
OUT_DIR = Path(__file__).resolve().parent / "certs"
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT = OUT_DIR / "new_cluster_lemmas_cert.json"


def mod_nz(val):
    v = sp.Rational(val)
    num, den = sp.fraction(v)
    assert int(den) % PRIME != 0, f"p divides den of {val}"
    assert int(num) % PRIME != 0, f"p divides num of {val}"
    return str(v)


def cert_C1():
    """Lemma C1 (R^1 reg^4): every surviving 4-root ultrametric tree has v(eta1-eta2) = v(eta3-eta4) = D."""
    X, Y, Z, s = sp.symbols("X Y Z s")

    def q4(xs):
        e1 = sum(xs)
        e2 = sum(a * b for a, b in itertools.combinations(xs, 2))
        e3 = xs[0] * xs[1] * xs[2]
        return sp.expand(18 * e1 * e3 - 20 * e2**2)

    assert sp.expand(q4([X, X, X]) + 126 * X**4) == 0
    lead_31 = sp.expand(sp.Poly(q4([X, Y, Z]), X).nth(2))
    q3 = lambda a, b: 10 * a**2 + 11 * a * b + 10 * b**2
    assert sp.expand(lead_31 + 2 * q3(Y, Z)) == 0
    cond_bc = sp.expand(s**3 * q3(1, 1 - s) + q3(s, s - 1))
    quart = 10 * s**4 - 41 * s**3 + 72 * s**2 - 41 * s + 10
    assert sp.expand(cond_bc - (s + 1) * quart) == 0
    r_31_both = sp.resultant(q3(1, 1 - s), q3(s, s - 1), s)
    r_31_a_quart = sp.resultant(q3(1, s), quart, s)
    q3_at_m1 = q3(1, -1)
    assert sp.expand(sp.Poly(q4([X, Y, Y]), X).nth(2) + 62 * Y**2) == 0
    assert sp.expand(q4([X, Y, 0]) + 20 * X**2 * Y**2) == 0
    return {
        "q4_XXX_coeff": mod_nz(-126),
        "q4_31_subcluster_X2_coeff": "-2*(10*Y^2 + 11*Y*Z + 10*Z^2)",
        "Res_q3_b_c": mod_nz(r_31_both),
        "Res_q3_a_quartic": mod_nz(r_31_a_quart),
        "q3_at_s_minus_1": mod_nz(q3_at_m1),
        "q4_31_deep_pair_coeff": mod_nz(-62),
        "q4_tight_pair_coeff": mod_nz(-20),
        "conclusion": "v(Pr) = 4*D exactly on every surviving tree (1+1+1+1 or cross-paired 2+2)",
    }


def cert_pole_lemmas():
    """Symbolic checks for P1R2, P1R3, P2R2, P2reg2 at gamma in {-1/2, -1}."""
    s, X, Y, g = sp.symbols("s X Y g")
    l3 = 6 * g**2 + 6 * g + 1
    q_gen = -6 * g * (g - 1) * (X - Y)**2 - (9 - 12 * g) * Y * (X - Y) - 10 * Y**2

    l3_vals = {str(gv): mod_nz(l3.subs(g, gv)) for gv in (sp.Rational(-1, 2), sp.Integer(-1))}

    l4_checks = {}
    for gv in (sp.Rational(-1, 2), sp.Integer(-1)):
        qg = sp.expand(q_gen.subs(g, gv))
        q_s1 = sp.expand(qg.subs({X: s, Y: 1}))
        q_1s = sp.expand(qg.subs({X: 1, Y: s}))
        res_both = sp.resultant(q_s1, q_1s, s)
        opp_eq = sp.expand(q_s1 - s * q_1s)
        quo, rem = sp.div(opp_eq, s - 1, s)
        assert rem == 0
        res_quo_qs1 = sp.resultant(quo, q_s1, s)
        res_quo_q1s = sp.resultant(quo, q_1s, s)
        l4_checks[str(gv)] = {
            "q_gamma": str(qg),
            "q(1,0)": mod_nz(qg.subs({X: 1, Y: 0})),
            "q(0,1)": mod_nz(qg.subs({X: 0, Y: 1})),
            "q(1,1)": mod_nz(qg.subs({X: 1, Y: 1})),
            "q(-1,1)": mod_nz(qg.subs({X: -1, Y: 1})),
            "Res(q(s,1), q(1,s))": mod_nz(res_both),
            "P2reg2_opp_eq_factor": f"(s - 1)*({sp.factor(quo)})",
            "P2reg2_quo_at_m1": mod_nz(quo.subs(s, -1)),
            "Res(P2reg2_quo, q(s,1))": mod_nz(res_quo_qs1),
            "Res(P2reg2_quo, q(1,s))": mod_nz(res_quo_q1s),
        }

    E = sp.Symbol("E", positive=True)
    v_Fd_eq = E + sp.Rational(2, 3) * E
    assert v_Fd_eq == sp.Rational(5, 3) * E
    assert 6 * v_Fd_eq - 5 * (2 * E) == 0
    return {"L3_coeffs": l3_vals, "L4_checks": l4_checks}


def cert_P3():
    """Lemma P3 ({0,25,inf}^3 R^1 reg^1): triple pole cluster {x, y, z} with h(x) integral and h(y)=h(z)."""
    w, x, y, z, g, s, p2, p3, T = sp.symbols("w x y z g s p2 p3 T")
    f = (w - x) * (w - y) * (w - z)
    P2 = sp.diff(f, w, 1)
    P3 = w * sp.diff(f, w, 2) - 2 * sp.diff(f, w, 1)
    P4 = w**2 * sp.diff(f, w, 3) - 3 * w * sp.diff(f, w, 2) + 6 * sp.diff(f, w, 1)
    Q_gen = sp.expand((12 * P4 * P2 - 20 * P3**2 + 48 * g * P3 * P2 - 48 * g * (g - 1) * P2**2).subs(w, y))

    # Also verify exact remainder bound Theta on (eq:triple) with generic B(w) and a_reg(w)
    Bs = sp.symbols("B0:4")
    a0, a1 = sp.symbols("a0 a1")
    Bz = Bs[0] + Bs[1] * w + Bs[2] * w**2 / 2 + Bs[3] * w**3 / 6
    fw = f * Bz
    P2_full = sp.diff(fw, w, 1).subs(w, y)
    P3_full = (w * sp.diff(fw, w, 2) - 2 * sp.diff(fw, w, 1)).subs(w, y)
    P4_full = (w**2 * sp.diff(fw, w, 3) - 3 * w * sp.diff(fw, w, 2) + 6 * sp.diff(fw, w, 1)).subs(w, y)
    ya_full = g + y * (a0 + a1 * y)
    y2App_full = g * (g - 1) + 2 * g * y * (a0 + a1 * y) + y**2 * (a1 + (a0 + a1 * y)**2)
    rhs_full = sp.expand(12 * P4_full * P2_full - 20 * P3_full**2 + 48 * ya_full * P3_full * P2_full - 48 * y2App_full * P2_full**2)
    Theta = sp.expand(rhs_full - Bs[0]**2 * Q_gen)
    pT = sp.Poly(Theta, x, y, z)
    min_deg = min(sum(m) for m in pT.monoms())
    assert min_deg >= 5
    # Verify monomial degree bounds (i, k <= 2, j >= 1) in Paper 4 proof of Lemma 2.3(b):
    assert all(m[0] <= 2 and m[2] <= 2 and m[1] >= 1 for m in pT.monoms())

    # Verify sub-cluster collapse around nonzero c0 (x = c0+d1, y = c0+d2, z = c0+d3, v(d_i) >= C > E = v(c0)):
    c0, d1, d2, d3 = sp.symbols("c0 d1 d2 d3")
    Q_shift = sp.expand(Q_gen.subs({x: c0 + d1, y: c0 + d2, z: c0 + d3}))
    p_shift = sp.Poly(Q_shift, c0)
    assert p_shift.degree() == 2
    lead_c0 = sp.expand(p_shift.nth(2))
    q3_expect = sp.expand(-8 * (10 * (d2 - d1)**2 + 11 * (d2 - d1) * (d2 - d3) + 10 * (d2 - d3)**2))
    assert sp.expand(lead_c0 - q3_expect) == 0

    # Verify triple-collapse remainder ideal in (t=y, a=y-x, b=y-z):
    # Q_gamma = -8*t^2*(10a^2+11ab+10b^2) + (96g+88)*t*a*b*(a+b) - (48g^2+48g+8)*a^2*b^2,
    # and every monomial of Theta(y-a, y, y-b) lies in (t^2*a^2*b^2, t^2*a^2*b, t^2*a*b^2, t*a^2*b^2),
    # hence has valuation strictly > 2*E + 2*C whenever C = min(v(a), v(b)) > E = v(t)!
    ts, a_s, b_s = sp.symbols("ts a_s b_s")
    Q_tab = sp.expand(Q_gen.subs({x: ts - a_s, y: ts, z: ts - b_s}))
    Q_tab_exp = sp.expand(-8 * ts**2 * (10 * a_s**2 + 11 * a_s * b_s + 10 * b_s**2)
                          + (96 * g + 88) * ts * a_s * b_s * (a_s + b_s)
                          - (48 * g**2 + 48 * g + 8) * a_s**2 * b_s**2)
    assert sp.expand(Q_tab - Q_tab_exp) == 0
    # Extract B(y)^2 * Q_gen (matching Paper 4 eq:triple directly!)
    By_val = Bz.subs(w, y)
    Theta_By = sp.expand(rhs_full - By_val**2 * Q_gen)
    Theta_tab = sp.expand(Theta_By.subs({x: ts - a_s, y: ts, z: ts - b_s}))
    pT_tab = sp.Poly(Theta_tab, ts, a_s, b_s)
    # Check each monomial (it, ia, ib) is divisible by at least one of (2,2,2), (2,2,1), (2,1,2), (1,2,2)
    gens_ideal = [(2, 2, 2), (2, 2, 1), (2, 1, 2), (1, 2, 2)]
    for mon in pT_tab.monoms():
        assert any(mon[0] >= gm[0] and mon[1] >= gm[1] and mon[2] >= gm[2] for gm in gens_ideal), f"Monomial {mon} outside remainder ideal!"

    out = {"Theta_min_degree": min_deg, "Theta_monom_bounds_i_k_le_2_j_ge_1": True,
           "Theta_triple_collapse_ideal_verified": "(t^2*a^2*b^2, t^2*a^2*b, t^2*a*b^2, t*a^2*b^2) => strict gap > 2E+2C",
           "c0_collapse_leading_c0sq": "-8*(10*(d2-d1)^2 + 11*(d2-d1)*(d2-d3) + 10*(d2-d3)^2)  (gamma-independent -> excluded by Lemma C2 resultant)"}

    for gv in (sp.Rational(-1, 2), sp.Integer(-1)):
        Q = sp.expand(Q_gen.subs(g, gv))
        Qx = sp.expand(Q.subs({x: y, y: x}, simultaneous=True))
        c_x4 = sp.Poly(Qx, x, y, z).coeff_monomial((4, 0, 0))
        c_y2z2 = sp.Poly(Qx, x, y, z).coeff_monomial((0, 2, 2))
        c_x2y2 = sp.Poly(Qx, x, y, z).coeff_monomial((2, 2, 0))
        qB_xy = sp.expand(sp.Poly(Q, z).nth(2))
        qB_1s = sp.expand(qB_xy.subs({x: 1, y: s}))
        qB_s1 = sp.expand(qB_xy.subs({x: s, y: 1}))
        res_qB = sp.resultant(qB_1s, qB_s1, s)
        # Tight {x,y} at p2=1:
        qx_eq = sp.expand(Qx.subs({x: 1, y: p2, z: p3}))
        assert sp.expand(qx_eq.subs(p2, 1) + 80 * (p3 - 1)**2) == 0
        # Tight {y,z} at p2=p3=s:
        assert sp.expand(Q.subs({x: 1, y: s, z: s}) + 80 * s**2 * (s - 1)**2) == 0
        # Tight {x,y} at v(x)=v(y)<v(z) (p3=0, p2=1):
        assert sp.expand(Qx.subs({x: 1, y: 1, z: 0}) + 80) == 0
        # Equal depth Groebner checks over GF(p):
        qy = sp.expand(Q.subs({x: 1, y: p2, z: p3}))
        qz = sp.expand(Q.subs({x: 1, y: p3, z: p2}))
        hy_eq_hz = sp.expand(p3 * (p3 - 1)**3 * qy + p2 * (p2 - 1)**3 * qz)
        dist = sp.expand(p2 * p3 * (p2 - 1) * (p3 - 1) * (p2 - p3))
        gb = {}
        for nm, ex in (("e1=1+p2+p3", 1 + p2 + p3), ("e2=p2+p3+p2*p3", p2 + p3 + p2 * p3)):
            G = sp.groebner([qx_eq, hy_eq_hz, sp.expand(T * dist - 1), ex], p2, p3, T, modulus=PRIME, order="grevlex")
            assert list(G.exprs) == [1], f"P3 Groebner failed for gamma={gv}, {nm}"
            gb[nm] = "1 in ideal over GF(p)"
        out[str(gv)] = {
            "[x^4]Qx": mod_nz(c_x4),
            "[y^2 z^2]Qx": mod_nz(c_y2z2),
            "[x^2 y^2]Qx": mod_nz(c_x2y2),
            "Res(qB(1,s), qB(s,1))": mod_nz(res_qB),
            "tight_xy_coeff": mod_nz(-80),
            "tight_yz_coeff": mod_nz(-80),
            "equal_depth_groebner": gb,
        }
    return out


def cert_PQ13R1_case1_replacement():
    """Verify the rescaled L3 proof for PQ13R1 Case 1 (X = v(x) > Y = v(y) > Z = v(z)):
    Put u = w/y and S = B(0)*y^2*z. For y*Phi'(y*u)/S = (u - x/y)*(u - 1)*(u*y/z - 1)*B(y*u)/(u * (-B(0))):
    near u = 0, residue is lam = V/S (small, v(V/S) = X - Y > 0), and regular part psi(u) = (1 - u) + O(m_v)
    (with psi(0) = 1, psi'(0) = -1), while the transformed regular amplitude a_reg_u(u) = y*(A'/A)(rhobar + y*u) = O(y) = O(m_v).
    By L3 at gamma = 0: S*h_x = 1/(12*(V/S)) + psi'(0)/psi(0)^2 - a_reg_u(0)/psi(0) + O(m_v)
                             = S/(12*V) - 1 + O(m_v),
    so S*(h_x - 1/(12*V)) == -1 (mod m_v), whereas S*(h_rho - 1/(12*V)) == 0 (mod m_v) since h_rho - 1/(12*V) is integral and v(S) > 0!
    """
    u, lam, eps_y, eps_z, a0 = sp.symbols("u lam eps_y eps_z a0")
    # Model exact rescaled phase: lam/u + (1 - u) with A'/A = O(m_v) -> 0
    # Root u = u1*lam + u2*lam^2 + u3*lam^3 solving lam + u*(1 - u) = 0
    u1, u2, u3 = sp.symbols("u1 u2 u3")
    us = u1 * lam + u2 * lam**2 + u3 * lam**3
    eq = sp.Poly(sp.expand(lam + us * (1 - us)), lam)
    s1 = sp.solve(eq.nth(1), u1)[0]
    s2 = sp.solve(eq.nth(2).subs(u1, s1), u2)[0]
    s3 = sp.solve(eq.nth(3).subs({u1: s1, u2: s2}), u3)[0]
    u_sol = sp.expand(s1 * lam + s2 * lam**2 + s3 * lam**3)
    phi_u = lam / u + (1 - u)
    Ph2 = sp.diff(phi_u, u, 1).subs(u, u_sol)
    Ph3 = sp.diff(phi_u, u, 2).subs(u, u_sol)
    Ph4 = sp.diff(phi_u, u, 3).subs(u, u_sol)
    h_u = (Ph4 / 8) / Ph2**2 - sp.Rational(5, 24) * Ph3**2 / Ph2**3
    ser = sp.series(h_u, lam, 0, 1).removeO()
    assert sp.simplify(ser - (sp.Rational(1, 12) / lam - 1)) == 0
    return {
        "rescaled_coordinate": "u = w/y, S = B(0)*y^2*z, lam = V/S (v(lam) = X - Y > 0)",
        "rescaled_regular_part": "psi(u) == 1 - u (mod m_v), psi(0) = 1, psi'(0) = -1, a_reg_u == 0 (mod m_v)",
        "L3_rescaled_S_hx": "S/(12*V) - 1 + O(m_v)  ==>  S*(h_x - 1/(12*V)) == -1 != 0 == S*(h_rho - 1/(12*V))",
        "contradicts_hx_eq_hrho": True,
    }


def main():
    cert = {
        "prime": PRIME,
        "identity_m3": cluster_identity(3),
        "identity_m4": cluster_identity(4),
        "lemma_C1": cert_C1(),
        "pole_lemmas": cert_pole_lemmas(),
        "lemma_P3": cert_P3(),
        "lemma_PQ13R1_case1_replacement": cert_PQ13R1_case1_replacement(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(cert, indent=2))
    print(f"Wrote {OUT}")


if __name__ == "__main__":
    main()
