#!/usr/bin/env python3
"""Symbolic certificate for Theorem PQ-All (unified all-valuation integrality over P(R)Q(R) = 0).

THEOREM PQ-All.
Let v be any rank-one valuation of Q(C) centered at a closed point of the arithmetic plane model
above P(R) = 0 (with pi = P(R), V = s = b - t, o = t) or symmetrically Q(R) = 0 (with pi = Q(R),
V = t, o = s = b - t), with residue characteristic p = 1,000,003 and e = v(pi) > 0.
Assume Global Inputs (G1)-(G3) and Paper 4 Lemma (L3). Then:
  (A) At every finite center (v(b) >= 0) with b_bar != -2 (i.e. v(b + 2) = 0):
        v(V) >= e,  so  V / pi  and  tau_sigma / pi  lie in O_v.
  (B) At every infinite center (v(b) < 0):
        v(V / b) >= e,  so  V / (b * pi)  and  tau_sigma / (b * pi)  lie in O_v.

Moreover, at finite b with v(V) = 0, the ONLY allowed residue configuration is V_bar = o_bar = -1,
hence b_bar = -2 (the two R0 centers, already resolved at base level).

Proof structure (100% pure-algebraic; ZERO special-branch F04 input required):
  1. By Lemma PQ-base (T5 Target 3), v(t) >= min(0, v(b)) and v(s) >= min(0, v(b)).
     Write beta = max(0, -v(b)) >= 0, so v(b) >= -beta (with equality when beta > 0),
     and set v_rel = v(V) + beta >= 0, o_rel = v(o) + beta >= 0.
     When beta > 0 (b = inf), V/b + o/b = 1 implies min(v_rel, o_rel) = 0.
  2. Suppose for contradiction that v_rel < e.
     Then F/V = (c0/V) + c_s + (o/V) c_t (for P=0; symmetrically with c_t, c_s for Q=0) satisfies:
       - v(pi / V) = e - v(V) = (e - v_rel) + beta > 0,
       - v(pi * o / V) = e + o_rel - v_rel >= e - v_rel > 0.
     Hence F/V reduces modulo m_v to -kappa * W(z) where W(z) = P(z)Q(z)(25 - z) and
     kappa = (rho - 25) Q(rho) rho P'(rho) (resp. (sigma - 25) P(sigma) sigma Q'(sigma)) is a unit.
     Thus F/V is primitive over O_v, R is the unique root near rho (resp. sigma), and the four
     roots of F_* are simple pole-adjacent roots near {rhobar, sigma, sigmabar, 25} (resp.
     {sigmabar, rho, rhobar, 25}) for Phi'^# = k_R Phi' / V.
  3. Exact pole decomposition of Phi'^#(z) = (F(z)/V) / (z W(z)) (verified symbolically below):
       Phi'^#(z) = rho_opp / (z - sigma) + rho_opp / (z - sigmabar) + psi_rest(z),
     where rho_opp = k_R * (o / V) has valuation e + o_rel - v_rel > 0 and is IDENTICAL at both
     conjugate opposite poles (sigma, sigmabar), while every non-leading term of
     psi_sigma(z) := Phi'^#(z) - rho_opp / (z - sigma) has coefficients in m_v (since
     v(pi) = e > 0, v(pi/V) > 0, v(rho_opp) > 0, and v(R - rho) = e > 0) and is regular at sigma
     (all pairwise pole differences are units). Hence in O_v[[z - sigma]] (and at sigmabar):
       psi_z0(z) == -kappa(rho) / z   (mod m_v),   with unit constant term -kappa(rho)/z0.
  4. By Paper 4 Lemma (L3) (certified directly from h = k_R N / D below), at gamma = 0 (poles at PQ=0):
       h^#(z_p) = 1 / (12 * rho_opp) + eps(p),
       eps(p) == psi'(p)/psi(p)^2 - (A'/A)(p)/psi(p) = (25 + p) / (2 * kappa * (25 - p))  (mod m_v),
     where A'/A = -1/(2z) + 1/(25 - z).
     If {sigma, sigmabar} were paired with each other in (G3), the identical pole 1/(12*rho_opp)
     cancels identically in h^#(z_sigma) - h^#(z_sigmabar) = 0, forcing
       0 == eps(sigma) - eps(sigmabar) = 25 (sigma - sigmabar) / (kappa (25 - sigma)(25 - sigmabar)) (mod m_v),
     impossible because numerator and denominator are p-units!
     Therefore {sigma, sigmabar} CANNOT pair with each other: they MUST cross-pair with {rhobar, 25}!
  5. Compare the four (L3) leading pole valuations of h^#:
       - at rhobar:         -e                          (leading k_R h^# == +1/12)
       - at 25:             -e + v_rel - beta           (leading k_R h^# == -V_bar/12 when v_rel = beta = 0)
       - at sigma, sigmabar: -e + v_rel - o_rel (twice) (leading k_R h^# == (V/o)_bar/12 when v_rel = o_rel = 0)
     Cross-pairing requires ALL FOUR valuations to be equal:
       -e = -e + v_rel - beta = -e + v_rel - o_rel   ==>   v_rel = beta = o_rel.
     * Case (B), beta > 0 (b = inf): min(v_rel, o_rel) = 0 contradicts v_rel = o_rel = beta > 0!
     * Case (A), beta = 0 (finite b): forces v(V) = v(o) = 0, and equality of leading coefficients
       1/12 = -V_bar/12 = (V_bar / o_bar)/12 forces V_bar = -1 and o_bar = -1, hence b_bar = -2,
       contradicting b_bar != -2!
  6. Therefore v_rel >= e in BOTH (A) and (B).
     Dividing F = c0 + V c_V + o c_o by pi (in A) or b*pi (in B) yields F/pi in O_v[z] (resp.
     F/(b*pi) in O_v[z]). Dividing by the monic factor z - R in O_v[z] preserves integrality of
     all coefficients of F_*/pi (resp. F_*/(b*pi)). By the weighted-homogeneous monic Ferrari
     cubic F_fer(tau_sigma) = 0, tau_sigma/pi (resp. tau_sigma/(b*pi)) lies in O_v.        QED.
"""
import hashlib
import json
import sys
from pathlib import Path
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"))
from p4_lemmas import fstar_symbolic, z, R, b, t
from p4_common import P as PRIME

OUT_DIR = Path(__file__).resolve().parent / "certs"
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT = OUT_DIR / "theorem_pq_all_cert.json"


def unit_in_Qi(x):
    """For x in Q(i) with p = 1000003 = 3 mod 4 (so i not in F_p), x is a p-unit iff N(x) is a p-unit."""
    x = sp.expand(sp.nsimplify(x))
    re = sp.Rational(sp.re(x))
    im = sp.Rational(sp.im(x))
    N = re * re + im * im
    num, den = sp.fraction(sp.Rational(N))
    assert int(den) % PRIME != 0, f"p divides denominator of {x}: {N}"
    return int(num) % PRIME != 0, str(N), str(x)


def verify_L3_second_order_exact():
    """Independently verify Paper 4 Lemma (L3) up to O(rho) from first principles:
       Phi'(z0 + w) = rho/w + c + d*w + e2*w^2 + O(w^3),
       A'/A = a0 + a1*w + O(w^2)  (gamma = 0 at PQ=0 poles),
       h = -(A''/A)/(2 Phi_2) + ((A'/A) Phi_3/2 + Phi_4/8)/Phi_2^2 - 5 Phi_3^2/(24 Phi_2^3).
    """
    rho, c, d, e2, e3, a0, a1, a2 = sp.symbols("rho c d e2 e3 a0 a1 a2")
    # Root w = w1*rho + w2*rho^2 + w3*rho^3 solving rho + w*(c + d*w + e2*w^2 + e3*w^3) = 0
    w1, w2, w3 = sp.symbols("w1 w2 w3")
    w = w1 * rho + w2 * rho**2 + w3 * rho**3
    eq = sp.expand(rho + w * (c + d * w + e2 * w**2 + e3 * w**3))
    eq_p = sp.Poly(eq, rho)
    s1 = sp.solve(eq_p.nth(1), w1)[0]
    s2 = sp.solve(eq_p.nth(2).subs(w1, s1), w2)[0]
    s3 = sp.solve(eq_p.nth(3).subs({w1: s1, w2: s2}), w3)[0]
    w_sol = sp.expand(s1 * rho + s2 * rho**2 + s3 * rho**3)
    assert sp.series(rho + w_sol * (c + d * w_sol + e2 * w_sol**2 + e3 * w_sol**3), rho, 0, 4).removeO() == 0

    wsym = sp.Symbol("wsym")
    phi1 = rho / wsym + c + d * wsym + e2 * wsym**2 + e3 * wsym**3
    Ph2 = sp.diff(phi1, wsym, 1).subs(wsym, w_sol)
    Ph3 = sp.diff(phi1, wsym, 2).subs(wsym, w_sol)
    Ph4 = sp.diff(phi1, wsym, 3).subs(wsym, w_sol)
    Ap = a0 + a1 * w_sol + a2 * w_sol**2
    App = sp.diff(a0 + a1 * wsym + a2 * wsym**2, wsym).subs(wsym, w_sol) + Ap**2
    h_expr = -App / (2 * Ph2) + (Ap * Ph3 / 2 + Ph4 / 8) / Ph2**2 - sp.Rational(5, 24) * Ph3**2 / Ph2**3
    ser = sp.series(h_expr, rho, 0, 1).removeO()
    expected = sp.Rational(1, 12) / rho + d / c**2 - a0 / c
    diff = sp.simplify(ser - expected)
    assert diff == 0, f"L3 mismatch: {diff}"

    # Verify also that exact Paper 4 rational formula k_R * N / D matches the same h(z) formula!
    F, f, phi1_p4, alpha = fstar_symbolic()
    Pz = z**2 + 6 * z + 25
    Qz = z**2 - 6 * z + 25
    Om = z * Pz * Qz * (25 - z)
    Om0 = Om / z
    Om25 = Om / (25 - z)
    kR = (R - 25) * Pz.subs(z, R) * Qz.subs(z, R)
    dF = sp.diff(F, z)
    JF = sp.diff(F, z, 2) * Om - 2 * dF * sp.diff(Om, z)
    KF = sp.diff(F, z, 3) * Om**2 - 3 * sp.diff(F, z, 2) * Om * sp.diff(Om, z) + 3 * dF * (2 * sp.diff(Om, z)**2 - Om * sp.diff(Om, z, 2))
    D_p4 = 24 * Om * dF**3
    N_p4 = (-3 * (3 * Om0**2 - 4 * Om0 * Om25 + 8 * Om25**2) * dF**2
            + 6 * (-Om0 + 2 * Om25) * JF * dF + 3 * KF * dF - 5 * JF**2)
    # At a stationary point F(z) = 0, Phi' = F / (kR * Om), so substitute F = 0 via symbolic F_sym(z)
    Ffun = sp.Function("Ffun")(z)
    Omfun = sp.Function("Omfun")(z)
    # Test directly with A'/A = -1/(2z) + 1/(25-z) at F(z) = 0 using generic derivatives F1, F2, F3
    F1, F2, F3 = sp.symbols("F1 F2 F3")
    Alog = -sp.Rational(1, 2) / z + 1 / (25 - z)
    Alog2 = sp.diff(Alog, z) + Alog**2
    # Express Phi_j = d^{j-1}/dz^{j-1} (Ffun / (kR * Om)) at Ffun = 0
    sub0 = {Ffun: 0, sp.diff(Ffun, z): F1, sp.diff(Ffun, z, 2): F2, sp.diff(Ffun, z, 3): F3}
    Ph2_g = sp.simplify(sp.diff(Ffun / (kR * Om), z, 1).subs(sub0))
    Ph3_g = sp.simplify(sp.diff(Ffun / (kR * Om), z, 2).subs(sub0))
    Ph4_g = sp.simplify(sp.diff(Ffun / (kR * Om), z, 3).subs(sub0))
    h_from_A = sp.simplify(-Alog2 / (2 * Ph2_g) + (Alog * Ph3_g / 2 + Ph4_g / 8) / Ph2_g**2 - sp.Rational(5, 24) * Ph3_g**2 / Ph2_g**3)
    JF_g = F2 * Om - 2 * F1 * sp.diff(Om, z)
    KF_g = F3 * Om**2 - 3 * F2 * Om * sp.diff(Om, z) + 3 * F1 * (2 * sp.diff(Om, z)**2 - Om * sp.diff(Om, z, 2))
    D_g = 24 * Om * F1**3
    N_g = (-3 * (3 * Om0**2 - 4 * Om0 * Om25 + 8 * Om25**2) * F1**2
           + 6 * (-Om0 + 2 * Om25) * JF_g * F1 + 3 * KF_g * F1 - 5 * JF_g**2)
    h_from_p4 = sp.simplify(kR * N_g / D_g)
    assert sp.simplify(h_from_A - h_from_p4) == 0, "A(z) formula mismatch with Paper 4 N/D!"

    return {
        "L3_expansion": "1/(12*rho) + d/c^2 - a0/c + O(rho)",
        "A_prime_over_A": "-1/(2*z) + 1/(25 - z)",
        "matches_Paper4_kR_N_over_D": True,
    }


def main():
    assert PRIME % 4 == 3
    l3_cert = verify_L3_second_order_exact()

    F, f, phi1, alpha = fstar_symbolic()
    Pz = z**2 + 6 * z + 25
    Qz = z**2 - 6 * z + 25
    PR = Pz.subs(z, R)
    QR = Qz.subs(z, R)
    W = Pz * Qz * (25 - z)
    Om = z * W
    kR = (R - 25) * PR * QR

    # Exact decomposition F = c0 + s*cs + t*ct
    c0 = PR * QR * (R * W + (R - 25) * z * Pz * Qz)
    cs = (R - 25) * QR * (PR * z * sp.diff(Pz, z) * Qz * (25 - z) - R * sp.diff(PR, R) * W)
    ct = (R - 25) * PR * (QR * z * Pz * sp.diff(Qz, z) * (25 - z) - R * sp.diff(QR, R) * W)
    assert sp.expand(F - (c0 + (b - t) * cs + t * ct)) == 0

    # Verify exact pole decomposition of Phi'^# = F / (V * z * W)
    # On P=0: V = s, o = t:
    s_sym, o_sym = sp.symbols("s o")
    phi_P = (c0 + s_sym * cs + o_sym * ct) / (s_sym * Om)
    phi_P_explicit = (
        (PR * QR / s_sym) * (R / z + (R - 25) / (25 - z))
        + (R - 25) * QR * (PR * sp.diff(Pz, z) / Pz - R * sp.diff(PR, R) / z)
        + (o_sym / s_sym) * (R - 25) * PR * (QR * sp.diff(Qz, z) / Qz - R * sp.diff(QR, R) / z)
    )
    assert sp.simplify(phi_P - phi_P_explicit) == 0

    # On Q=0: V = t, o = s:
    phi_Q = (c0 + o_sym * cs + s_sym * ct) / (s_sym * Om)
    phi_Q_explicit = (
        (PR * QR / s_sym) * (R / z + (R - 25) / (25 - z))
        + (R - 25) * PR * (QR * sp.diff(Qz, z) / Qz - R * sp.diff(QR, R) / z)
        + (o_sym / s_sym) * (R - 25) * QR * (PR * sp.diff(Pz, z) / Pz - R * sp.diff(PR, R) / z)
    )
    assert sp.simplify(phi_Q - phi_Q_explicit) == 0

    # Verify Ferrari weighted homogeneity of degree 3 in (X, zeta, f3, f2, f1, f0)
    X_f, lam, z4, f3s, f2s, f1s, f0s = sp.symbols("X_f lam z4 f3s f2s f1s f0s")
    F_fer = (X_f**3 - f2s * X_f**2 + (f1s * f3s - 4 * z4 * f0s) * X_f
             - (f0s * f3s**2 - 4 * z4 * f0s * f2s + z4 * f1s**2))
    assert sp.expand(F_fer.subs({X_f: lam * X_f, z4: lam * z4, f3s: lam * f3s, f2s: lam * f2s, f1s: lam * f1s, f0s: lam * f0s}) - lam**3 * F_fer) == 0

    # Compute exact eps(p) and eps(p1) - eps(p2) at both P=0 and Q=0 (and for BOTH conjugates of rho!)
    Alog = -sp.Rational(1, 2) / z + 1 / (25 - z)
    places = {}
    for name, native_poly, opp_poly in (("P=0", Pz, Qz), ("Q=0", Qz, Pz)):
        native_roots = sp.solve(native_poly, z)
        opp_roots = sp.solve(opp_poly, z)
        p1, p2 = opp_roots
        place_recs = []
        for rho in native_roots:
            if name == "P=0":
                kap = sp.simplify((rho - 25) * Qz.subs(z, rho) * rho * sp.diff(Pz, z).subs(z, rho))
            else:
                kap = sp.simplify((rho - 25) * Pz.subs(z, rho) * rho * sp.diff(Qz, z).subs(z, rho))
            # Reduced regular part psi(z) = -kap / z
            psi = -kap / z
            eps_expr = sp.simplify(sp.diff(psi, z) / psi**2 - Alog / psi)
            eps_expected = sp.simplify((25 + z) / (2 * kap * (25 - z)))
            assert sp.simplify(eps_expr - eps_expected) == 0

            e1 = sp.simplify(eps_expr.subs(z, p1))
            e2 = sp.simplify(eps_expr.subs(z, p2))
            ediff = sp.simplify(e1 - e2)
            ediff_expected = sp.simplify(25 * (p1 - p2) / (kap * (25 - p1) * (25 - p2)))
            assert sp.simplify(ediff - ediff_expected) == 0

            ok_kap, N_kap, s_kap = unit_in_Qi(kap)
            ok_diff, N_diff, s_diff = unit_in_Qi(ediff)
            assert ok_kap and ok_diff

            # Verify all pairwise pole differences and pole values are units
            poles = native_roots + opp_roots + [sp.Integer(25)]
            for i, a in enumerate(poles):
                assert unit_in_Qi(a)[0]
                for bb_ in poles[i + 1:]:
                    assert unit_in_Qi(a - bb_)[0]

            place_recs.append({
                "rho": str(rho),
                "opp_poles": [str(p1), str(p2)],
                "kappa": s_kap,
                "kappa_norm": N_kap,
                "eps_p1": str(e1),
                "eps_p2": str(e2),
                "eps_diff": s_diff,
                "eps_diff_norm": N_diff,
                "eps_diff_is_p_unit": ok_diff,
            })
        places[name] = place_recs

    # Verify why b_bar = -2 is the UNIQUE finite-b exception for cross-pairing:
    Vb, ob = sp.symbols("Vb ob")
    sol_exc = sp.solve([sp.Eq(sp.Rational(1, 12), -Vb / 12), sp.Eq(sp.Rational(1, 12), Vb / (12 * ob))], [Vb, ob], dict=True)
    assert sol_exc == [{Vb: -1, ob: -1}]

    cert = {
        "theorem": "Theorem PQ-All: V/pi, tau_sigma/pi integral at all finite centers with b_bar != -2; V/(b*pi), tau_sigma/(b*pi) integral at all b = inf centers",
        "prime": PRIME,
        "L3_verification": l3_cert,
        "exact_pole_decomposition_verified": True,
        "ferrari_weighted_homogeneity_verified": True,
        "unique_finite_exception": {"V_bar": -1, "o_bar": -1, "b_bar": -2},
        "places": places,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(cert, indent=2))
    print(f"Wrote {OUT}")


if __name__ == "__main__":
    main()
