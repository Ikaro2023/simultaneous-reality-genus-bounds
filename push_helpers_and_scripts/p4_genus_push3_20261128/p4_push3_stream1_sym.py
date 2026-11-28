#!/usr/bin/env python3
"""Paper 4 Exact Genus Push-3 — Stream 1 Symbolic, Q(i), and Closed-Point Certificates.

Certifies:
  1. Theorem PQ22-TightTight (Exact Exclusion of Tight-Tight Cross-Pairing at gamma = 0):
     - Rational-function identity in O_v[x0, t]_{(m_v, x0, t)} (valid over ALL rank-one valuations,
       including non-discrete valuations, with no completeness assumption):
         A(x0, t) = t^2 * V * (h(x0(1+t)) + h(x0(1-t)))  with  A(0, t) = 1/4 - t^2/6  (exact!)
         D(x0, t) = t^3 * V * (h(x0(1+t)) - h(x0(1-t)))  with  D(0, t) = (3*t^2 - 5)/24 (unit at 0!)
         I(x0, t) = (25/9) * A(x0, t)^3 / D(x0, t)^2     in O_v[x0, t]_{(m_v, x0, t)}
         I(0, t)  = I0(t^2) = 25*(3 - 2*t^2)^3 / (27*(5 - 3*t^2)^2)   (universal in t^2)
         dI/dx0 |_{(0,0)} = kappa := 6*a0 - 4*B1/B0  (independent of B2, B3, a1, a2!)
     - Exact closed-point inequality kappa(rho)^2 / B0(rho) != kappa(rhobar)^2 / B0(rhobar) at
       BOTH PQ22R1 centres (h=[818182, 1] P at r0=25/11 and h=[857149, 1] Q at r0=-25/7), verified
       BOTH directly from live curve reduced phase Phi'_0(z) over F_p[rho]/(X(rho)) AND exactly
       over Q(i) with p-unit norm check and exact signed mod-p equality!
  2. Exact rational valuation-table verification for ALL 19 PQ22R1 Push-3 generators (3 remaining
     regimes, continuous endpoints a = 1/4 and a = 1/2) AND the 2 new PQ-11 Push-3 generators
     (extending Push-2's 32 generators across all 5 discrete profiles: 1a, 1b, 2a, 2b-i, 2b-ii).

Writes: certs/push3_stream1_sym.json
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
from p4_places import enumerate_centres
from p4_push3_common import run_f22_negative_selftest

PRIME = P
OUT = HERE / "certs" / "push3_stream1_sym.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def unit_in_Q(val):
    v = sp.Rational(val)
    num, den = sp.fraction(v)
    assert int(den) % PRIME != 0 and int(num) % PRIME != 0, f"Zero or pole mod p: {v}"
    return str(v)


def cert_PQ22_tight_tight_symbolic():
    """Exact SymPy rational-function proof of Theorem PQ22-TightTight in O_v[x0, t]_{(x0, t)}."""
    x0, t, u, B0, B1, B2, B3, a0, a1, a2 = sp.symbols("x0 t u B0 B1 B2 B3 a0 a1 a2")
    # Generic regular cofactor B(w) and amplitude A'/A(rho+w) with higher jets B2, B3, a1, a2 symbolic
    B_u = B0 + x0 * B1 * u + sp.Rational(1, 2) * x0**2 * B2 * u**2 + sp.Rational(1, 6) * x0**3 * B3 * u**3
    # Expand phi_u as an explicit Laurent polynomial in u so u^2*Ph2, u^3*x0*Ph3, u^4*x0^2*Ph4 are pure polynomials!
    phi_u = sp.expand(x0 * (u - 2 + (1 - t**2) / u) * B_u)
    Alog_u = a0 + a1 * x0 * u + a2 * x0**2 * u**2
    u2_Ph2 = sp.expand(u**2 * sp.diff(phi_u, u, 1) / x0)
    u3_xPh3 = sp.expand(u**3 * sp.diff(phi_u, u, 2) / x0)
    u4_x2Ph4 = sp.expand(u**4 * sp.diff(phi_u, u, 3) / x0)
    dAlog_du = sp.diff(Alog_u, u)

    def cleared_t3_Vh(sign):
        """Return polynomial numerator N_red for t^3 * V * h(x0*(1 + sign*t)) = N_red*(1-t^2)/(192*r^3*B_r^3)."""
        r = 1 + sign * t
        B_r = sp.expand(B_u.subs(u, r))
        # Verify exact factorization Ph2(r) = (2*sign*t / r) * B_r via u^2*Ph2(r) == 2*sign*t*r*B_r
        assert sp.expand(u2_Ph2.subs(u, r) - 2 * sign * t * r * B_r) == 0
        q2 = sp.expand(2 * sign * t * B_r)          # = r * Ph2
        q3 = sp.expand(u3_xPh3.subs(u, r))          # = x0 * r^3 * Ph3
        q4 = sp.expand(u4_x2Ph4.subs(u, r))         # = x0^2 * r^4 * Ph4
        Ap = sp.expand(Alog_u.subs(u, r))
        x2_App = sp.expand(x0 * dAlog_du.subs(u, r) + x0**2 * Ap**2)
        poly_bracket = sp.expand(
            -12 * x2_App * r**4 * q2**2
            + 12 * x0 * Ap * r**2 * q3 * q2
            + 3 * r * q4 * q2
            - 5 * q3**2
        )
        return sp.expand(sign * B0 * poly_bracket)

    Np_red = cleared_t3_Vh(+1)
    Nm_red = cleared_t3_Vh(-1)
    B_p = B_u.subs(u, 1 + t)
    B_m = B_u.subs(u, 1 - t)
    # After cancelling (1+t) in h_+ and (1-t) in h_-, exact common denominator is:
    #   D_unit = 192 * (1 - t^2)^2 * B_p^3 * B_m^3
    # with t^3*V*h_+ = Np_red*(1-t)^3*B_m^3 / D_unit and t^3*V*h_- = Nm_red*(1+t)^3*B_p^3 / D_unit!
    D_unit = sp.expand(192 * (1 - t**2)**2 * B_p**3 * B_m**3)
    D_unit_00 = sp.factor(D_unit.subs({x0: 0, t: 0}))
    assert D_unit_00 == 192 * B0**6

    # Check exact t-divisibility of sum numerator (so A = t^2*V*(h_+ + h_-) = A_num / D_unit has NO t-pole!)
    S_num_t = sp.expand(Np_red * (1 - t)**3 * B_m**3 + Nm_red * (1 + t)**3 * B_p**3)
    D_num = sp.expand(Np_red * (1 - t)**3 * B_m**3 - Nm_red * (1 + t)**3 * B_p**3)
    assert sp.expand(S_num_t.subs(t, 0)) == 0, "t^-3 pole failed to cancel in h_+ + h_-!"
    A_num = sp.quo(S_num_t, t, t)
    assert sp.expand(A_num * t - S_num_t) == 0

    # Verify both A = A_num / D_unit and D = D_num / D_unit are EVEN in t!
    assert sp.expand(A_num.subs(t, -t) - A_num) == 0
    assert sp.expand(D_num.subs(t, -t) - D_num) == 0
    assert sp.expand(D_unit.subs(t, -t) - D_unit) == 0

    # 2. Evaluate exact x0 = 0 specializations A(0, t), D(0, t) and first x0-derivatives at x0 = 0!
    D_u0 = sp.expand(D_unit.subs(x0, 0))
    D_u1 = sp.expand(sp.diff(D_unit, x0).subs(x0, 0))
    A_n0 = sp.expand(A_num.subs(x0, 0))
    A_n1 = sp.expand(sp.diff(A_num, x0).subs(x0, 0))
    D_n0 = sp.expand(D_num.subs(x0, 0))
    D_n1 = sp.expand(sp.diff(D_num, x0).subs(x0, 0))

    A_0t = sp.simplify(A_n0 / D_u0)
    D_0t = sp.simplify(D_n0 / D_u0)
    assert sp.simplify(A_0t - (sp.Rational(1, 4) - sp.Rational(1, 6) * t**2)) == 0
    assert sp.simplify(D_0t - (3 * t**2 - 5) / 24) == 0
    D_00 = sp.simplify(D_0t.subs(t, 0))
    assert D_00 == sp.Rational(-5, 24)

    A1_t = sp.simplify((A_n1 * D_u0 - A_n0 * D_u1) / D_u0**2)
    D1_t = sp.simplify((D_n1 * D_u0 - D_n0 * D_u1) / D_u0**2)
    assert sp.simplify(A1_t.subs(t, 0) - (a0 / 2 - B1 / (2 * B0))) == 0
    assert sp.simplify(D1_t.subs(t, 0) - (5 * B1 / (24 * B0))) == 0

    # 3. Verify I(x0, t) = (25/9) * A(x0, t)^3 / D(x0, t)^2 = (25/9) * A_num^3 / (D_unit * D_num^2)
    #    Denominator at (0, 0) is D_unit(0,0) * D_num(0,0)^2 = 192*B0^6 * (-40*B0^6)^2 = unit!
    D_num_00 = sp.factor(D_num.subs({x0: 0, t: 0}))
    assert D_num_00 == -40 * B0**6
    I_0t = sp.factor(sp.Rational(25, 9) * A_0t**3 / D_0t**2)
    I_0t_expected = sp.factor(25 * (3 - 2 * t**2)**3 / (27 * (5 - 3 * t**2)**2))
    assert sp.simplify(I_0t - I_0t_expected) == 0
    assert sp.simplify(I_0t.subs(t, 0) - 1) == 0

    I1_t = sp.factor(sp.simplify(I_0t * (3 * A1_t / A_0t - 2 * D1_t / D_0t)))
    I1_0 = sp.simplify(I1_t.subs(t, 0))
    kappa_expected = 6 * a0 - 4 * B1 / B0
    assert sp.simplify(I1_0 - kappa_expected) == 0
    for sym in (B2, B3, a1, a2):
        assert sym not in I1_t.free_symbols

    return {
        "common_unit_den_at_00": str(D_unit_00),
        "D_num_at_00": str(D_num_00),
        "A_0t_exact": "1/4 - t^2/6",
        "D_0t_exact": "(3*t^2 - 5)/24",
        "D_00_exact": unit_in_Q(D_00),
        "I_0t_exact": "25*(3 - 2*t^2)^3 / (27*(5 - 3*t^2)^2)",
        "I_00_exact": "1",
        "I1_0_exact": "6*a0 - 4*B1/B0",
        "A_and_D_even_in_t": True,
        "I1_independent_of_B2_B3_a1_a2": True,
        "ring_of_validity": "O_v[x0, t]_{(m_v, x0, t)} (all rank-one valuations, incl. non-discrete)",
    }


def cert_PQ22_closed_points_dual():
    """Verify kappa(rho)^2/B0(rho) != kappa(rhobar)^2/B0(rhobar) at BOTH PQ22R1 closed points:
      (a) directly from live curve reduced phase Phi'_0(z) in F_p[rho]/(X(rho)), AND
      (b) independently over Q(i) with exact p-unit norm check and exact mod-p agreement!
    """
    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

    ocs = [x for x in p4_cert["open_centres_other122"] if "PQ^2 PQ^2" in " | ".join(x["configs"])]
    assert len(ocs) == 2

    results = []
    for oc in ocs:
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], 120)
        matched = None
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) == (
                oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]
            ):
                matched = (idx, r, c)
                break
        assert matched is not None
        idx, r, c = matched
        K = c["F2"].K
        r0, b0 = c["r0"], c["beta"]

        # Identify vanishing quadratic X in {P, Q} and verify exact stationarity of reduced phase Phi'_0
        van = None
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
            q_lin, rem_p = divmod(num_p, RX([K(25), s6, K(1)]))
            if rem_p.is_zero():
                # Verify num_p(z) = c_lead * (z - r0) * X(z) exactly!
                assert q_lin.degree() == 1 and q_lin(r0).is_zero()
                c_lead = q_lin[1]
                assert not c_lead.is_zero()
                van = ("P" if is_P else "Q", is_P, s6, opp_s6, alpha, c_lead)
                break
        assert van is not None
        van_name, is_P, s6, opp_s6, alpha, c_lead = van

        # Method (a): Exact evaluation in K2 = F_p[rho]/(X(rho)) directly from derivatives of
        # Phi'_0(z) = alpha/z + 1/(25 - z) + b0 * O'(z)/O(z)
        mod_ctx = fmpz_mod_poly_ctx(P)
        K2 = fq_default_ctx(P, 2, "rho", modulus=mod_ctx([25, int(s6), 1]))
        rho = K2.gen()
        rb = K2(int(-s6)) - rho
        a_k2, b0_k2, opp_k2 = K2(int(alpha)), K2(int(b0)), K2(int(opp_s6))

        def eval_phi_jets(z):
            inv_z = K2(1) / z
            inv_25 = K2(1) / (K2(25) - z)
            Oz = z * z + opp_k2 * z + K2(25)
            dOz = K2(2) * z + opp_k2
            # Phi'_0(z) = alpha/z + 1/(25-z) + b0 * dOz/Oz
            p1 = a_k2 * inv_z + inv_25 + b0_k2 * dOz / Oz
            # Phi''_0(z) = -alpha/z^2 + 1/(25-z)^2 + b0 * (2*Oz - dOz^2)/Oz^2
            p2 = -a_k2 * inv_z**2 + inv_25**2 + b0_k2 * (K2(2) * Oz - dOz**2) / Oz**2
            # Phi'''_0(z) = 2*alpha/z^3 + 2/(25-z)^3 + b0 * (2*dOz*(dOz^2 - 3*Oz))/Oz^3
            p3 = K2(2) * a_k2 * inv_z**3 + K2(2) * inv_25**3 + b0_k2 * (K2(2) * dOz * (dOz**2 - K2(3) * Oz)) / Oz**3
            a0_z = -(K2(1) / K2(2)) * inv_z + inv_25
            return p1, p2, p3, a0_z

        p1_r, B0_r, p3_r, a0_r = eval_phi_jets(rho)
        p1_rb, B0_rb, p3_rb, a0_rb = eval_phi_jets(rb)
        assert p1_r.is_zero() and p1_rb.is_zero(), "Phi'_0 must vanish at rho and rhobar!"
        assert not B0_r.is_zero() and not B0_rb.is_zero()
        # Since Phi'_0(rho+w) = w*(B0 + B1*w + ...), B0 = Phi''_0(rho), B1 = Phi'''_0(rho)/2,
        # so 4*B1/B0 = 2*Phi'''_0(rho)/Phi''_0(rho) and kappa = 6*a0 - 2*Phi'''_0/Phi''_0!
        kappa_r = K2(6) * a0_r - K2(2) * p3_r / B0_r
        kappa_rb = K2(6) * a0_rb - K2(2) * p3_rb / B0_rb
        inv_r = kappa_r**2 / B0_r
        inv_rb = kappa_rb**2 / B0_rb
        diff_fp = inv_r - inv_rb
        assert not diff_fp.is_zero()

        # Cross-check against logarithmic-derivative formula for B_red(z) = c_lead*(z-r0)*(z-rb)/(z*(25-z)*O(z)):
        B0_log_r = K2(int(c_lead)) * (rho - K2(int(r0))) * (rho - rb) / (rho * (K2(25) - rho) * (rho**2 + opp_k2 * rho + K2(25)))
        assert B0_log_r == B0_r, "Direct derivative B0 mismatch with factored form!"

        # Method (b): Exact Q(i) rational-field proof (characteristic 0!)
        # For P: r0 = 25/11, rho = -3 + 4i; for Q: r0 = -25/7, rho = 3 + 4i
        r0_Q = sp.Rational(25, 11) if is_P else sp.Rational(-25, 7)
        assert (int(sp.fraction(r0_Q)[0]) * pow(int(sp.fraction(r0_Q)[1]), P - 2, P)) % P == int(r0)
        z_s = sp.Symbol("z")
        s6_Q = 6 if is_P else -6
        opp_Q = -6 if is_P else 6
        Oz_Q = z_s**2 + opp_Q * z_s + 25
        # Determine exact b0_Q and alpha_Q from the closed-point condition that X(z) | num_p(z):
        b0_sym = sp.Symbol("b0_sym")
        Or0_Q = Oz_Q.subs(z_s, r0_Q)
        dOr0_Q = sp.diff(Oz_Q, z_s).subs(z_s, r0_Q)
        alpha_sym = r0_Q / (r0_Q - 25) - b0_sym * r0_Q * dOr0_Q / Or0_Q
        Phi1_Q = alpha_sym / z_s + 1 / (25 - z_s) + b0_sym * sp.diff(Oz_Q, z_s) / Oz_Q
        rho_Qi = (-3 + 4 * sp.I) if is_P else (3 + 4 * sp.I)
        rb_Qi = (-3 - 4 * sp.I) if is_P else (3 - 4 * sp.I)
        b0_sol = sp.solve(sp.simplify(Phi1_Q.subs(z_s, rho_Qi)), b0_sym)
        assert len(b0_sol) == 1
        b0_Q = sp.Rational(b0_sol[0])
        assert (int(sp.fraction(b0_Q)[0]) * pow(int(sp.fraction(b0_Q)[1]), P - 2, P)) % P == int(b0)
        Phi1_exact = sp.simplify(Phi1_Q.subs(b0_sym, b0_Q))
        assert sp.simplify(Phi1_exact.subs(z_s, r0_Q)) == 0
        assert sp.simplify(Phi1_exact.subs(z_s, rho_Qi)) == 0
        assert sp.simplify(Phi1_exact.subs(z_s, rb_Qi)) == 0
        Phi2_exact = sp.diff(Phi1_exact, z_s, 1)
        Phi3_exact = sp.diff(Phi1_exact, z_s, 2)
        Alog_exact = -sp.Rational(1, 2) / z_s + 1 / (25 - z_s)

        def q_inv(pt):
            b0_p = sp.simplify(Phi2_exact.subs(z_s, pt))
            p3_p = sp.simplify(Phi3_exact.subs(z_s, pt))
            a0_p = sp.simplify(Alog_exact.subs(z_s, pt))
            kap_p = sp.simplify(6 * a0_p - 2 * p3_p / b0_p)
            return sp.expand(sp.simplify(kap_p**2 / b0_p))

        inv_r_Q = q_inv(rho_Qi)
        inv_rb_Q = q_inv(rb_Qi)
        diff_Qi = sp.expand(inv_r_Q - inv_rb_Q)
        # diff_Qi is purely imaginary: 2*Im(inv_r_Q)*I, so its Q(i)-norm is (2*Im)^2!
        assert sp.re(diff_Qi) == 0
        im_diff = sp.Rational(sp.im(diff_Qi))
        norm_diff = unit_in_Q(im_diff**2)

        # Verify exact mod-p match between Q(i) and F_p[rho]/(X(rho))!
        # Note rho_Qi = (-s6_Q/2) + 4*I => I = (rho + s6/2) / 4 in K2!
        I_k2 = (rho + K2(int(s6)) / K2(2)) / K2(4)
        assert I_k2 * I_k2 == K2(P - 1)
        im_n, im_d = sp.fraction(im_diff)
        diff_from_Q = (K2(int(im_n) % P) / K2(int(im_d) % P)) * I_k2
        assert diff_from_Q == diff_fp, f"Q(i) vs F_p[rho] signed mismatch: {diff_from_Q} != {diff_fp}"

        results.append({
            "h": oc["h"],
            "vanishing": van_name,
            "r0_Q": str(r0_Q),
            "b0_Q": str(b0_Q),
            "r0_mod_p": str(r0),
            "b0_mod_p": str(b0),
            "kappa2_over_B0_rho_Fp": str(inv_r),
            "kappa2_over_B0_rhobar_Fp": str(inv_rb),
            "diff_Fp": str(diff_fp),
            "diff_Qi": str(diff_Qi),
            "diff_Qi_norm": norm_diff,
            "nonzero_mod_p": True,
            "matches_Q_reduction": True,
        })
    return results


def cert_valuation_tables():
    """Exact rational verification of valuation lower bounds for:
      - All 19 PQ22R1 Push-3 generators across all 3 remaining regimes (normalized v(V) = 1),
      - The 2 new PQ-11 Push-3 generators (extending Push-2's 32) across all 5 discrete profiles (normalized v(pi) = 1).
    """
    R = sp.Rational
    # --- A. PQ22R1 (normalize v(V) = 1) ---
    # 3 regimes after Theorem PQ22-TightTight eliminates all tight pairs:
    #   1. within_pole:     a = 1/2, v(Dc)=2, v(V)=1, v(Fd)=0, v(t_in)>=1/2, v(t_cr)=0, v(tp)>=1/2, v(a1),v(a0)>=1/2, v(b1),v(b0)>=1, v(Pr)=2
    #   2. cross_equal_sep: a = 1/2, v(Dc)=2, v(V)=1, v(Fd)=1, v(t_in)=0,    v(t_cr)>=1/2, v(tp)>=1/2, v(a1),v(a0)>=1/2, v(b1),v(b0)>=1, v(Pr)=0
    #   3. cross_unequal(a) for a in [1/4, 1/2): linear in a, so check endpoints a=1/4 and a=1/2!
    #      v(Dc)=4a, v(V)=1, v(Fd)=2a, v(t_in)=0, v(t_cr)>=a, v(tp)>=a, v(a1),v(a0)>=a, v(b1),v(b0)>=1, v(Pr)=0
    pq22_regimes = {
        "within_pole":      {"V": R(1), "Dc": R(2), "Fd": R(0), "t_in": R(1, 2), "tp": R(1, 2), "a1": R(1, 2), "a0": R(1, 2), "b1": R(1), "b0": R(1), "Pr": R(2)},
        "cross_equal_sep":  {"V": R(1), "Dc": R(2), "Fd": R(1), "t_in": R(0),    "tp": R(1, 2), "a1": R(1, 2), "a0": R(1, 2), "b1": R(1), "b0": R(1), "Pr": R(0)},
        "cross_unequal_14": {"V": R(1), "Dc": R(1), "Fd": R(1, 2), "t_in": R(0), "tp": R(1, 4), "a1": R(1, 4), "a0": R(1, 4), "b1": R(1), "b0": R(1), "Pr": R(0)},
        "cross_unequal_12": {"V": R(1), "Dc": R(2), "Fd": R(1), "t_in": R(0),    "tp": R(1, 2), "a1": R(1, 2), "a0": R(1, 2), "b1": R(1), "b0": R(1), "Pr": R(0)},
    }
    pq22_gens = {
        # 16 Push-2 generators
        "Dc/V": lambda v: v["Dc"] - v["V"],
        "b1/V": lambda v: v["b1"] - v["V"],
        "b0/V": lambda v: v["b0"] - v["V"],
        "Pr": lambda v: v["Pr"],
        "Ft^2/V": lambda v: 2 * (v["Fd"] + v["t_in"]) - v["V"],
        "a1^4/V": lambda v: 4 * v["a1"] - v["V"],
        "a0^4/V": lambda v: 4 * v["a0"] - v["V"],
        "tp^4/V": lambda v: 4 * v["tp"] - v["V"],
        "a1^2*Ft/V": lambda v: 2 * v["a1"] + v["Fd"] + v["t_in"] - v["V"],
        "a0^2*Ft/V": lambda v: 2 * v["a0"] + v["Fd"] + v["t_in"] - v["V"],
        "tp^2*Ft/V": lambda v: 2 * v["tp"] + v["Fd"] + v["t_in"] - v["V"],
        "a1*a0*Ft/V": lambda v: v["a1"] + v["a0"] + v["Fd"] + v["t_in"] - v["V"],
        "a1*tp*Ft/V": lambda v: v["a1"] + v["tp"] + v["Fd"] + v["t_in"] - v["V"],
        "a0*tp*Ft/V": lambda v: v["a0"] + v["tp"] + v["Fd"] + v["t_in"] - v["V"],
        "a1^2*tp^2/V": lambda v: 2 * v["a1"] + 2 * v["tp"] - v["V"],
        "a0^2*tp^2/V": lambda v: 2 * v["a0"] + 2 * v["tp"] - v["V"],
        # 3 NEW Push-3 generators unlocked by Theorem PQ22-TightTight!
        "V^2/Dc": lambda v: 2 * v["V"] - v["Dc"],
        "a1^4/Dc": lambda v: 4 * v["a1"] - v["Dc"],
        "V*Fd*t_in^2/Dc": lambda v: v["V"] + v["Fd"] + 2 * v["t_in"] - v["Dc"],
    }
    pq22_tbl = {}
    for gname, fn in pq22_gens.items():
        row = {rn: str(fn(rv)) for rn, rv in pq22_regimes.items()}
        assert all(fn(rv) >= 0 for rv in pq22_regimes.values()), (gname, row)
        pq22_tbl[gname] = row

    # --- B. PQ-11 (normalize v(pi) = 1) ---
    # 5 discrete profiles certified in Push-2 & Codex audit (all denominators exact with zero cancellation):
    pq11_profiles = {
        "1a":    {"pi": R(1), "w": R(1),    "V": R(2),    "gR0": R(1),    "grho0": R(1),    "grb0": R(2),    "grb1": R(1),    "Dc": R(2),    "Fd": R(0),    "thR": R(-1),    "thrho": R(-1),    "thrb": R(0),     "Pr": R(2)},
        "1b":    {"pi": R(1), "w": R(1, 3), "V": R(4, 3), "gR0": R(1, 3), "grho0": R(1, 3), "grb0": R(4, 3), "grb1": R(2, 3), "Dc": R(4, 3), "Fd": R(0),    "thR": R(-1, 3), "thrho": R(-1, 3), "thrb": R(0),     "Pr": R(4, 3)},
        "2a":    {"pi": R(1), "w": R(1),    "V": R(2),    "gR0": R(1),    "grho0": R(1),    "grb0": R(2),    "grb1": R(1),    "Dc": R(2),    "Fd": R(1),    "thR": R(-1),    "thrho": R(-1),    "thrb": R(-1),    "Pr": R(0)},
        "2b-i":  {"pi": R(1), "w": R(1),    "V": R(2),    "gR0": R(1),    "grho0": R(1),    "grb0": R(2),    "grb1": R(1, 2), "Dc": R(1),    "Fd": R(1, 2), "thR": R(-1),    "thrho": R(-1),    "thrb": R(-3, 2), "Pr": R(0)},
        "2b-ii": {"pi": R(1), "w": R(3),    "V": R(4),    "gR0": R(1),    "grho0": R(3),    "grb0": R(4),    "grb1": R(1),    "Dc": R(2),    "Fd": R(1),    "thR": R(-1),    "thrho": R(-3),    "thrb": R(-3),    "Pr": R(0)},
    }
    pq11_new_gens = {
        "grb1*V/(gR0*Dc)": lambda v: v["grb1"] + v["V"] - v["gR0"] - v["Dc"],
        "grb1*w/pi":       lambda v: v["grb1"] + v["w"] - v["pi"],
    }
    pq11_tbl = {}
    for gname, fn in pq11_new_gens.items():
        row = {pn: str(fn(pv)) for pn, pv in pq11_profiles.items()}
        assert all(fn(pv) >= 0 for pv in pq11_profiles.values()), (gname, row)
        pq11_tbl[gname] = row

    return {
        "PQ22R1_19_generators_all_nonnegative": True,
        "PQ22R1_new_3_bounds": {k: pq22_tbl[k] for k in ("V^2/Dc", "a1^4/Dc", "V*Fd*t_in^2/Dc")},
        "PQ11_new_2_all_nonnegative": True,
        "PQ11_new_2_bounds": pq11_tbl,
    }


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    cert = {
        "task": "Paper 4 Exact Genus Push-3 — Stream 1 Symbolic, Q(i), and Closed-Point Certificates",
        "prime": PRIME,
        "f22_negative_selftest_passed": True,
        "PQ22_tight_tight_symbolic": cert_PQ22_tight_tight_symbolic(),
        "PQ22_tight_tight_closed_points": cert_PQ22_closed_points_dual(),
        "valuation_tables": cert_valuation_tables(),
        "elapsed_sec": round(time.time() - t0, 2),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"DONE ({cert['elapsed_sec']}s): Stream 1 symbolic, Q(i), and closed-point certificates PASSED! Wrote {OUT}")


if __name__ == "__main__":
    main()
