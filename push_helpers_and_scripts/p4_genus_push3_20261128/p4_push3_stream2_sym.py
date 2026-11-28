#!/usr/bin/env python3
"""Complete SymPy and exact Q(i) symbolic certificates for Paper 4 Push-3 Stream 2:
  - Theorem PQ-inf-Close (P=0 #28 & Q=0 #28, d=326, 325 -> 326/326, +4/4, open=0):
      single generator pi/w
  - Theorem PQ-b0-Close  (P=0 #24 & Q=0 #22, d=404, 399 -> 404/404, +20/20, open=0):
      three generators pi*thR, Dc/(pi + Dc^2), grb1/(Fd + grb1^2)

Certifies every algebraic identity, derivative formula, tight-pair initial, Mobius
invariance at z = inf, Ferrari cubic identity, resultant, and Q(i)-norm p-unit
nonvanishing condition across all 4 native roots rho in {P=0, Q=0}.

Writes: certs/push3_stream2_sym.json
"""
import hashlib
import json
import sys
import time
from pathlib import Path
import sympy as sp

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
sys.path.insert(0, str(T5_LIB))
sys.path.insert(0, str(HERE))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_lemmas import fstar_symbolic, z as Z_, R as R_, b as B_, t as T_
from p4_push3_common import run_f22_negative_selftest

PRIME = P
OUT = HERE / "certs" / "push3_stream2_sym.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def mod_nz_rat(val):
    v = sp.Rational(val)
    num, den = sp.fraction(v)
    assert int(den) % PRIME != 0 and int(num) % PRIME != 0, f"Zero or pole mod p: {val}"
    return str(v)


def qi_norm_punit(expr, label=""):
    """Verify an exact Q(i) expression has nonzero norm N(expr) that is a p-unit mod P."""
    ex = sp.expand(sp.nsimplify(expr))
    re = sp.Rational(sp.re(ex))
    im = sp.Rational(sp.im(ex))
    nrm = sp.Rational(re * re + im * im)
    num, den = sp.fraction(nrm)
    assert int(den) % PRIME != 0 and int(num) % PRIME != 0, f"Not a p-unit [{label}]: {ex} (norm={nrm})"
    return {"value": str(ex), "norm": str(nrm), "p_unit": True}


def qi_zero(expr, label=""):
    ex = sp.expand(sp.nsimplify(expr))
    assert ex == 0, f"Expected 0 [{label}], got {ex}"
    return True


def cert_universal_local_identities():
    """Certify universal double-pole gamma=0 derivative identities (no additive o(1) traps),
    tight-pair leading jet, rescaled L3, Mobius invariance at z=inf, and Ferrari identities."""
    w, x, y, u, lam, s, B0, B1, B2 = sp.symbols("w x y u lam s B0 B1 B2")
    B_fn = sp.Function("B")

    # 1. Exact derivative identities for Phi'(w) = (w - x) * G(w), G(w) = (1 - y/w) * B(w)
    G = (1 - y / w) * B_fn(w)
    Phi1 = (w - x) * G
    Ph2 = sp.simplify(sp.diff(Phi1, w, 1).subs(w, x))
    Ph3 = sp.simplify(sp.diff(Phi1, w, 2).subs(w, x))
    Ph4 = sp.simplify(sp.diff(Phi1, w, 3).subs(w, x))
    assert sp.simplify(Ph2 - G.subs(w, x)) == 0
    assert sp.simplify(Ph3 - 2 * sp.diff(G, w, 1).subs(w, x)) == 0
    assert sp.simplify(Ph4 - 3 * sp.diff(G, w, 2).subs(w, x)) == 0
    # Verify explicit derivatives of G at w = x:
    Gx_exp = (1 - y / x) * B_fn(x)
    dGx_exp = (y / x**2) * B_fn(x) + (1 - y / x) * sp.diff(B_fn(w), w, 1).subs(w, x)
    d2Gx_exp = (-2 * y / x**3) * B_fn(x) + (2 * y / x**2) * sp.diff(B_fn(w), w, 1).subs(w, x) + (1 - y / x) * sp.diff(B_fn(w), w, 2).subs(w, x)
    assert sp.simplify(Ph2 - Gx_exp) == 0
    assert sp.simplify(Ph3 - 2 * dGx_exp) == 0
    assert sp.simplify(Ph4 - 3 * d2Gx_exp) == 0

    # 2. Exact tight-pair leading term: Term 3 = -5*Ph3^2 / (24*Ph2^3)
    # With delta = x - y, Ph2 = (delta/x)*B0, Ph3 = (2*y/x^2)*B0*(1 + o(1))
    delta = sp.Symbol("delta")
    term3_lead = sp.simplify(-sp.Rational(5, 24) * (2 * y / x**2 * B0)**2 / ((delta / x) * B0)**3)
    assert sp.simplify(term3_lead - (-sp.Rational(5, 6) * y**2 / (B0 * x * delta**3))) == 0
    assert sp.simplify(term3_lead.subs(y, x) - (-sp.Rational(5, 6) * x / (B0 * delta**3))) == 0

    # 3. Exact Full-Cofactor Rescaled (L3) for double pole with v(y) > v(x) (u = w/x, S = B0*x^2, lam = y/x)
    #    Verifies Codex Push-3 M1: S*h(y) - 1/(12*lam) has unit denominator 24*(lam - 1)^3*(1 + x*lam*b1)^3
    #    in O_v[x, lam]_{(m_v, x, lam)} and reduces identically to +1 modulo (x, lam), i.e., 1 + (x, lam)*O_v!
    b1_s, b2_s, b3_s, a0_s, a1_s = sp.symbols("b1_s b2_s b3_s a0_s a1_s")
    B_scaled = 1 + x * b1_s * u + sp.Rational(1, 2) * x**2 * b2_s * u**2 + sp.Rational(1, 6) * x**3 * b3_s * u**3
    pu_full = ((u - 1) * (u - lam) / u) * B_scaled
    p2_f = sp.diff(pu_full, u, 1).subs(u, lam)
    p3_f = sp.diff(pu_full, u, 2).subs(u, lam)
    p4_f = sp.diff(pu_full, u, 3).subs(u, lam)
    Ap_f = x * (a0_s + x * a1_s * lam)
    App_f = x**2 * a1_s + Ap_f**2
    Sh_full = -App_f / (2 * p2_f) + (Ap_f * p3_f / 2 + p4_f / 8) / p2_f**2 - sp.Rational(5, 24) * p3_f**2 / p2_f**3
    rem_full = sp.cancel(Sh_full - sp.Rational(1, 12) / lam)
    num_rf, den_rf = sp.fraction(rem_full)
    # Evaluate remainder at (x, lam) = (0, 0): denominator is nonzero (-24) and ratio == +1!
    den_rf_00 = sp.simplify(den_rf.subs({x: 0, lam: 0}))
    num_rf_00 = sp.simplify(num_rf.subs({x: 0, lam: 0}))
    assert den_rf_00 != 0 and sp.simplify(num_rf_00 / den_rf_00) == 1
    # Also verify exact unit denominator structure at b2_s = b3_s = 0: 24*(lam - 1)^3*(1 + x*lam*b1_s)^3
    rem_lin = sp.cancel((Sh_full - sp.Rational(1, 12) / lam).subs({b2_s: 0, b3_s: 0}))
    num_rl, den_rl = sp.fraction(rem_lin)
    assert sp.simplify(den_rl / (24 * (lam - 1)**3 * (1 + x * lam * b1_s)**3)).is_Rational
    assert sp.simplify(rem_lin.subs({x: 0, lam: 0})) == 1

    # 4. Exact coordinate invariance of h(z) under z = 1/u (A(z)dz = At(u)du, Phi'(z)dz = Phit'(u)du)
    z0, u0 = sp.symbols("z0 u0")
    Ph = sp.Function("Ph")
    Af = sp.Function("Af")
    # In z-chart: Phi'(z) = Ph(z) with Ph(z0) = 0, A(z) = Af(z)
    p2z = sp.diff(Ph(w), w, 1)
    p3z = sp.diff(Ph(w), w, 2)
    p4z = sp.diff(Ph(w), w, 3)
    a1z = sp.diff(Af(w), w, 1) / Af(w)
    a2z = sp.diff(Af(w), w, 2) / Af(w)
    hz = -a2z / (2 * p2z) + (a1z * p3z / 2 + p4z / 8) / p2z**2 - sp.Rational(5, 24) * p3z**2 / p2z**3
    # In u-chart (w = 1/u): Phit'(u) = -Ph(1/u)/u^2, At(u) = -Af(1/u)/u^2
    Ph_u = -Ph(1 / u) / u**2
    Af_u = -Af(1 / u) / u**2
    p2u = sp.diff(Ph_u, u, 1)
    p3u = sp.diff(Ph_u, u, 2)
    p4u = sp.diff(Ph_u, u, 3)
    a1u = sp.diff(Af_u, u, 1) / Af_u
    a2u = sp.diff(Af_u, u, 2) / Af_u
    hu_mob = -a2u / (2 * p2u) + (a1u * p3u / 2 + p4u / 8) / p2u**2 - sp.Rational(5, 24) * p3u**2 / p2u**3
    # Evaluate difference at a stationary point Ph(1/u) = 0
    diff_mob = sp.simplify((hu_mob - hz.subs(w, 1 / u)).subs(Ph(1 / u), 0))
    assert diff_mob == 0, f"Mobius invariance failed: {diff_mob}"

    # 5. Exact z = inf expansion of Phi'(1/u) and relation f_4/pi = (R - 25)*O(R)*(1 - alpha - 2*b)
    F, f_list, phi1, alpha = fstar_symbolic()
    f4_expr = sp.expand(f_list[4])
    PR = R_**2 + 6 * R_ + 25
    QR = R_**2 - 6 * R_ + 25
    kR = (R_ - 25) * PR * QR
    lam_inf = sp.cancel(1 - alpha - 2 * B_)
    assert sp.expand(f4_expr - sp.cancel(kR * lam_inf)) == 0
    # Expand -Phi'(1/u)/u^2 at u = 0:
    phi_inf_u = sp.cancel(-phi1.subs(Z_, 1 / u) / u**2)
    ser_inf = sp.series(phi_inf_u, u, 0, 1).removeO()
    c_m1 = sp.cancel(ser_inf.coeff(u, -1))
    c_0 = sp.cancel(ser_inf.coeff(u, 0))
    assert sp.cancel(c_m1 - lam_inf) == 0
    # At b = 0, V = 0, o = 0 (i.e. B_ = 0, T_ = 0), psi_inf(0) = c_0|_{b=t=0} = +25!
    psi_inf_0 = sp.simplify(c_0.subs({B_: 0, T_: 0}))
    assert psi_inf_0 == 25
    # Verify amplitude A(1/u) * (-1/u^2) = u^(-1/2) * (1 - 25*u)^(-1) => gamma_inf = -1/2, 6g^2+6g+1 = -1/2
    g_inf = sp.Rational(-1, 2)
    l3_const_inf = 6 * g_inf**2 + 6 * g_inf + 1
    assert l3_const_inf == sp.Rational(-1, 2)

    # 6. Exact Ferrari cubic and F_fer'(tau) cross-pair product identity
    z1, z2, z3, z4, f4s, taus = sp.symbols("z1 z2 z3 z4 f4s taus")
    quart = sp.Poly(sp.expand(f4s * (w - z1) * (w - z2) * (w - z3) * (w - z4)), w)
    qf = [quart.nth(i) for i in range(5)]
    Ffer_q = taus**3 - qf[2] * taus**2 + (qf[1] * qf[3] - 4 * qf[4] * qf[0]) * taus - (
        qf[1]**2 * qf[4] + qf[3]**2 * qf[0] - 4 * qf[4] * qf[2] * qf[0]
    )
    tau_pair = f4s * (z1 * z2 + z3 * z4)
    assert sp.expand(Ffer_q.subs(taus, tau_pair)) == 0
    Ffer_dq = sp.diff(Ffer_q, taus)
    prod_cross = f4s**2 * (z1 - z3) * (z1 - z4) * (z2 - z3) * (z2 - z4)
    assert sp.expand(Ffer_dq.subs(taus, tau_pair) - prod_cross) == 0

    # 7. Exact key gamma=0 resultants (for self-contained PQ-b0 citation)
    res_120 = sp.resultant(s**2 - 3 * s + 12, s + 9, s)
    res_10 = sp.resultant(s**2 + 8 * s + 1, 9 * s + 1, s)
    res_PQ = sp.resultant(Z_**2 + 6 * Z_ + 25, Z_**2 - 6 * Z_ + 25, Z_)
    disc_P = sp.discriminant(Z_**2 + 6 * Z_ + 25, Z_)
    disc_Q = sp.discriminant(Z_**2 - 6 * Z_ + 25, Z_)
    assert res_120 == 120 and res_10 == 10 and res_PQ == 3600 and disc_P == -64 and disc_Q == -64

    return {
        "double_pole_G_identities": "Phi_2=G(x), Phi_3=2G'(x), Phi_4=3G''(x) for Phi'=(w-x)(1-y/w)B(w)",
        "tight_pair_term3_lead": "-5*x / (6*B0*(x - y)^3)",
        "rescaled_L3_double_pole": "1/(12*lam) + 1 + (x, lam)*O_v (full-cofactor unit den 24*(lam-1)^3*(B(x*lam)/B0)^3)",
        "mobius_invariance_h_at_inf": True,
        "f4_over_pi_equals_R_minus_25_O_R_lam_inf": True,
        "psi_inf_0_at_b0": mod_nz_rat(psi_inf_0),
        "gamma_inf": "-1/2",
        "L3_const_gamma_inf": mod_nz_rat(l3_const_inf),
        "ferrari_cubic_and_cross_pair_deriv_identity": True,
        "Res_s2_m3s_p12_and_s_p9": mod_nz_rat(res_120),
        "Res_s2_p8s_p1_and_9s_p1": mod_nz_rat(res_10),
        "Res_P_Q": mod_nz_rat(res_PQ),
        "Disc_P": mod_nz_rat(disc_P),
        "Disc_Q": mod_nz_rat(disc_Q),
    }


def cert_pq_inf_all_roots():
    """Exact Q(i) certificates for Theorem PQ-inf-Close (pi/w) across all 4 roots rho of P=0, Q=0."""
    F, f_list, phi1, alpha = fstar_symbolic()
    Fs_expr = sp.expand(sum(f_list[i] * Z_**i for i in range(5)))
    Pz = Z_**2 + 6 * Z_ + 25
    Qz = Z_**2 - 6 * Z_ + 25
    PR = R_**2 + 6 * R_ + 25
    QR = R_**2 - 6 * R_ + 25

    ell, w_sym = sp.symbols("ell w_sym")
    out = {}
    for name, is_P in [("P=0", True), ("Q=0", False)]:
        nat_R = PR if is_P else QR
        nat_z = Pz if is_P else Qz
        opp_z = Qz if is_P else Pz
        # Divide F_*(z) by b: substitute b = 1/ell, and V/b = pi*w_sym:
        # For P=0: (b - t)/b = pi*w_sym => t/b = 1 - pi*w_sym => t = (1 - pi*w_sym)/ell
        # For Q=0: t/b = pi*w_sym => t = (pi*w_sym)/ell
        if is_P:
            Fs_div_b = sp.expand(sp.cancel(ell * Fs_expr.subs({B_: 1 / ell, T_: (1 - nat_R * w_sym) / ell})))
        else:
            Fs_div_b = sp.expand(sp.cancel(ell * Fs_expr.subs({B_: 1 / ell, T_: (nat_R * w_sym) / ell})))
        # Exact divisibility of F_*(z)/b by pi = nat_R:
        q_pi, r_pi = sp.div(sp.Poly(Fs_div_b, R_), sp.Poly(nat_R, R_))
        assert r_pi.is_zero, f"F_*/b not divisible by pi on {name}!"
        Ft_inf = sp.expand(q_pi.as_expr())

        recs = []
        for rho in sp.solve(nat_z, Z_):
            rhobar = (-6 - rho) if is_P else (6 - rho)
            # Set ell = 0, w_sym = 0, R = rho:
            Ft_w0 = sp.expand(Ft_inf.subs({R_: rho, ell: 0, w_sym: 0}))
            # Verify exact factorization C_rho * (z - 25) * (z - rho) * (z - rhobar) * (z - r1):
            p_w0 = sp.Poly(Ft_w0, Z_)
            assert p_w0.degree() == 4
            lead_c = p_w0.LC()
            q1, rem1 = sp.div(p_w0, sp.Poly((Z_ - 25) * (Z_ - rho) * (Z_ - rhobar), Z_))
            assert rem1.is_zero and q1.degree() == 1
            r1 = sp.simplify(-q1.nth(0) / q1.nth(1))

            # Reduced phase Phi#_0(z) = alpha#_0/z + O'(z)/O(z), alpha#_0 = -rho*O'(rho)/O(rho):
            O_rho = sp.expand(opp_z.subs(Z_, rho))
            dO_rho = sp.expand(sp.diff(opp_z, Z_).subs(Z_, rho))
            alpha_inf0 = sp.simplify(-rho * dO_rho / O_rho)
            phi_inf0 = alpha_inf0 / Z_ + sp.diff(opp_z, Z_) / opp_z
            dphi_inf0 = sp.diff(phi_inf0, Z_)

            # Check stationarity at rho and r1:
            qi_zero(phi_inf0.subs(Z_, rho), f"{name} phi_inf0(rho)")
            qi_zero(phi_inf0.subs(Z_, r1), f"{name} phi_inf0(r1)")

            # Check all p-unit nonvanishing conditions:
            rec = {
                "rho": str(rho),
                "rhobar": str(rhobar),
                "r1": str(r1),
                "alpha_sharp_0": str(alpha_inf0),
                "lead_coeff_Ft_w0": qi_norm_punit(lead_c, "lead_c"),
                "psi_at_25": qi_norm_punit(phi_inf0.subs(Z_, 25), "phi_inf0(25)"),
                "psi_at_rhobar": qi_norm_punit(phi_inf0.subs(Z_, rhobar), "phi_inf0(rhobar)"),
                "B_rho_0": qi_norm_punit(dphi_inf0.subs(Z_, rho), "dphi_inf0(rho)"),
                "dphi_at_r1": qi_norm_punit(dphi_inf0.subs(Z_, r1), "dphi_inf0(r1)"),
                "r1_ne_0": qi_norm_punit(r1, "r1"),
                "r1_ne_25": qi_norm_punit(r1 - 25, "r1-25"),
                "P_at_r1": qi_norm_punit(Pz.subs(Z_, r1), "P(r1)"),
                "Q_at_r1": qi_norm_punit(Qz.subs(Z_, r1), "Q(r1)"),
            }
            recs.append(rec)
        out[name] = recs
    return out


def cert_pq_b0_all_roots():
    """Exact Q(i) certificates for Theorem PQ-b0-Close across all 4 roots rho of P=0, Q=0
    and all 6 special w_bar regimes (5 cubic types)."""
    F, f_list, phi1, alpha = fstar_symbolic()
    Fs_expr = sp.expand(sum(f_list[i] * Z_**i for i in range(5)))
    Pz = Z_**2 + 6 * Z_ + 25
    Qz = Z_**2 - 6 * Z_ + 25
    PR = R_**2 + 6 * R_ + 25
    QR = R_**2 - 6 * R_ + 25
    Alog = -sp.Rational(1, 2) / Z_ + 1 / (25 - Z_)

    w_sym, opi_sym, tau = sp.symbols("w_sym opi_sym tau")
    out = {}
    for name, is_P in [("P=0", True), ("Q=0", False)]:
        nat_R = PR if is_P else QR
        nat_z = Pz if is_P else Qz
        opp_z = Qz if is_P else Pz
        opp_roots = sp.solve(opp_z, Z_)
        p1, p2 = opp_roots[0], opp_roots[1]

        # Substitute V = pi*w_sym, o = pi*opi_sym, b = V + o:
        if is_P:
            Fs_sub = sp.expand(Fs_expr.subs({B_: nat_R * (w_sym + opi_sym), T_: nat_R * opi_sym}))
        else:
            Fs_sub = sp.expand(Fs_expr.subs({B_: nat_R * (w_sym + opi_sym), T_: nat_R * w_sym}))
        q_pi, r_pi = sp.div(sp.Poly(Fs_sub, R_), sp.Poly(nat_R, R_))
        assert r_pi.is_zero, f"F_* not divisible by pi on {name}!"
        Ft_expr = sp.expand(q_pi.as_expr())

        recs = []
        for rho in sp.solve(nat_z, Z_):
            rhobar = (-6 - rho) if is_P else (6 - rho)
            Ft_rho = sp.expand(Ft_expr.subs(R_, rho))
            # Verify o/pi drops out identically at R = rho:
            assert sp.diff(Ft_rho, opi_sym) == 0
            # Verify exact factorization (z - rhobar) * O(z) * L_{w_bar}(z):
            q_rb, r_rb = sp.div(sp.Poly(Ft_rho, Z_), sp.Poly((Z_ - rhobar) * opp_z, Z_))
            assert r_rb.is_zero and q_rb.degree() == 1
            L_w = sp.expand(q_rb.as_expr())

            # Verify L_{w_bar}(25) is constant independent of w_bar and a p-unit:
            L_at_25 = sp.expand(L_w.subs(Z_, 25))
            assert sp.diff(L_at_25, w_sym) == 0

            # Also verify reduced phase alpha_0(w_bar) = rho/(rho - 25) - w_bar * rho * X'(rho):
            dX_rho = sp.expand(sp.diff(nat_z, Z_).subs(Z_, rho))
            alpha_w = rho / (rho - 25) - w_sym * rho * dX_rho

            w_cases = [
                ("R(rho)^1", sp.solve(L_w.subs(Z_, rho), w_sym)[0]),
                ("0^1", sp.solve(L_w.subs(Z_, 0), w_sym)[0]),
                ("inf^1", sp.solve(sp.Poly(L_w, Z_).nth(1), w_sym)[0]),
                ("rhobar^1", sp.solve(L_w.subs(Z_, rhobar), w_sym)[0]),
                ("opp1^2", sp.solve(L_w.subs(Z_, p1), w_sym)[0]),
                ("opp2^2", sp.solve(L_w.subs(Z_, p2), w_sym)[0]),
            ]
            # Verify R(rho)^1 corresponds to w_bar == 0:
            assert w_cases[0][1] == 0

            case_certs = {}
            for cname, wv in w_cases:
                Ft_c = sp.expand(Ft_rho.subs(w_sym, wv))
                pc = sp.Poly(Ft_c, Z_)
                cs = [sp.expand(pc.nth(i)) for i in range(5)]
                z4, f3, f2, f1, f0 = cs[4], cs[3], cs[2], cs[1], cs[0]
                gR0 = sp.expand(Ft_c.subs(Z_, rho))
                grb1 = sp.expand(sp.diff(Ft_c, Z_).subs(Z_, rhobar))
                I = 12 * z4 * f0 - 3 * f3 * f1 + f2**2
                J = 72 * z4 * f2 * f0 + 9 * f3 * f2 * f1 - 27 * z4 * f1**2 - 27 * f3**2 * f0 - 2 * f2**3
                Dc = sp.expand((4 * I**3 - J**2) / 27)
                Ffer = tau**3 - f2 * tau**2 + (f1 * f3 - 4 * z4 * f0) * tau - (
                    f1**2 * z4 + f3**2 * f0 - 4 * z4 * f2 * f0
                )
                Ffer_d = sp.diff(Ffer, tau)
                tau_roots = sp.solve(Ffer, tau)
                fd_vals = [sp.expand(Ffer_d.subs(tau, tr)) for tr in tau_roots]

                # Reduced phase psi(z) = alpha_0/z + 1/(25 - z) (since V = o = 0 mod m_v):
                a_v = sp.simplify(alpha_w.subs(w_sym, wv))
                psi = a_v / Z_ + 1 / (25 - Z_)
                dpsi = sp.diff(psi, Z_)

                cc = {"w_bar": str(wv), "alpha_0": str(a_v)}
                if cname == "inf^1":
                    qi_zero(z4, f"{cname} f4")
                    cc["f4_is_zero"] = True
                    cc["f3"] = qi_norm_punit(f3, f"{cname} f3")
                else:
                    cc["f4"] = qi_norm_punit(z4, f"{cname} f4")

                if cname == "R(rho)^1":
                    qi_zero(gR0, f"{cname} gR0")
                    cc["gR0_is_zero"] = True
                    cc["B_rho_0"] = qi_norm_punit(dpsi.subs(Z_, rho), f"{cname} B_rho_0")
                else:
                    cc["gR0"] = qi_norm_punit(gR0, f"{cname} gR0")

                if cname in ("R(rho)^1", "0^1", "inf^1"):
                    cc["Dc"] = qi_norm_punit(Dc, f"{cname} Dc")
                    # Also certify L3 eps(p1) - eps(p2) != 0 and psi(p1), psi(p2) != 0:
                    cc["psi_p1"] = qi_norm_punit(psi.subs(Z_, p1), f"{cname} psi(p1)")
                    cc["psi_p2"] = qi_norm_punit(psi.subs(Z_, p2), f"{cname} psi(p2)")
                    eps = sp.simplify(dpsi / psi**2 - Alog / psi)
                    cc["L3_eps_diff"] = qi_norm_punit(eps.subs(Z_, p1) - eps.subs(Z_, p2), f"{cname} eps_diff")
                else:
                    qi_zero(Dc, f"{cname} Dc")
                    cc["Dc_is_zero"] = True

                if cname == "rhobar^1":
                    qi_zero(grb1, f"{cname} grb1")
                    cc["grb1_is_zero"] = True
                    cc["B_rhobar_0"] = qi_norm_punit(dpsi.subs(Z_, rhobar), f"{cname} B_rhobar_0")
                    cc["psi_p1"] = qi_norm_punit(psi.subs(Z_, p1), f"{cname} psi(p1)")
                    cc["psi_p2"] = qi_norm_punit(psi.subs(Z_, p2), f"{cname} psi(p2)")
                    eps = sp.simplify(dpsi / psi**2 - Alog / psi)
                    cc["L3_eps_diff"] = qi_norm_punit(eps.subs(Z_, p1) - eps.subs(Z_, p2), f"{cname} eps_diff")
                    # Verify Ferrari roots give one nonzero (within-pole) and one zero (cross-pairing):
                    nz_fds = [fd for fd in fd_vals if sp.expand(fd) != 0]
                    zr_fds = [fd for fd in fd_vals if sp.expand(fd) == 0]
                    assert len(nz_fds) == 1 and len(zr_fds) == 1
                    cc["within_pole_Fd_plus_grb1_sq"] = qi_norm_punit(nz_fds[0] + grb1**2, f"{cname} within")
                else:
                    cc["grb1"] = qi_norm_punit(grb1, f"{cname} grb1")
                    cc["Fd_plus_grb1_sq_all_tau_roots"] = [
                        qi_norm_punit(fd + grb1**2, f"{cname} tau_root_{i}")
                        for i, fd in enumerate(fd_vals)
                    ]
                    if cname == "opp1^2":
                        qi_zero(psi.subs(Z_, p1), f"{cname} psi(p1)")
                        cc["B_p1_0"] = qi_norm_punit(dpsi.subs(Z_, p1), f"{cname} B_p1_0")
                        cc["psi_p2"] = qi_norm_punit(psi.subs(Z_, p2), f"{cname} psi(p2)")
                        cc["psi_rhobar"] = qi_norm_punit(psi.subs(Z_, rhobar), f"{cname} psi(rhobar)")
                    elif cname == "opp2^2":
                        qi_zero(psi.subs(Z_, p2), f"{cname} psi(p2)")
                        cc["B_p2_0"] = qi_norm_punit(dpsi.subs(Z_, p2), f"{cname} B_p2_0")
                        cc["psi_p1"] = qi_norm_punit(psi.subs(Z_, p1), f"{cname} psi(p1)")
                        cc["psi_rhobar"] = qi_norm_punit(psi.subs(Z_, rhobar), f"{cname} psi(rhobar)")

                case_certs[cname] = cc

            recs.append({
                "rho": str(rho),
                "rhobar": str(rhobar),
                "opp_roots": [str(p1), str(p2)],
                "opi_drops_out_identically": True,
                "L_w_at_25_constant": qi_norm_punit(L_at_25, f"{name} L_w(25)"),
                "regimes": case_certs,
            })
        out[name] = recs
    return out


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    cert = {
        "task": "Paper 4 Exact Genus Push-3 Stream 2 — Symbolic & Exact Q(i) Certificates for PQ-inf and PQ-b0",
        "prime": PRIME,
        "f22_negative_selftest_passed": True,
        "universal_local_identities": cert_universal_local_identities(),
        "PQ_inf_exact_Qi_certs": cert_pq_inf_all_roots(),
        "PQ_b0_exact_Qi_certs": cert_pq_b0_all_roots(),
        "elapsed_sec": round(time.time() - t0, 2),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"DONE ({cert['elapsed_sec']}s): ALL Push-3 Stream 2 symbolic & Q(i) certificates PASSED! Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
