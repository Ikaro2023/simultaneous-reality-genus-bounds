"""T5 Target 1: the four delta units at L_pm = R^2 +- 8R - 25 = 0, b = infinity.

LEMMA T1.  Let v be any rank-one valuation of Qbar(Gamma) centred at a closed point above
(L_pm(R) = 0, b = inf) of the arithmetic plane model over Z_(p) (p = 1,000,003), with
e = v(u) > 0, u = R - r (r the root of L_pm in the strict henselisation).  Then
            v(t/b) >= -2e,   i.e.  g := L_pm(R)^2 * t/b  (and L_pm^2 tau_sigma / b) is integral.

Proof (all quantities certified below; numbers in brackets refer to CHECKS keys):
 Suppose v(t/b) < -2e.  Then v(t) < v(b) < 0 (t-dominant regime).  Put beta = b/t,
 eps = 1/t, so v(beta) > 2e and E := v(eps) = v(beta) - v(b) > v(beta).
 F_*/t = G1(R,z) + beta*Gb(R,z) + eps*G0(R,z) has integral coefficients, reducing to
 G1(r,z) = 12 r (r-25)(r^2-25) (z-25)(z-r)(z-r')^2,  r' = -25/r                   [G1_factor]
 with 25, r, r' distinct, regular (not 0, 25, PQ-roots) except 25                [distinct]
 Hensel: quartic roots z25 ~ 25, zq ~ r (simple), za, zb ~ r' (a quadratic factor q2).
 Reduced Phi'^# = (z-r)G1(r,z)/(k_r Omega) = K (z-r)^2 (z-r')^2/(z P(z) Q(z)).
 Jets: h(z25) = 1/(12 rho) + O(1), rho = -eps (L3, gamma = -1, psi(25) unit)    [psi25]
       h(zq): L2 for the collision {zq, R}, x = zq - R, B_q(r) unit               [Bq]
       h(za), h(zb): L2 for {za, zb}, x' = za - zb, B'(r') unit, h(za) != h(zb)  [Bp]
 Partition {za,zb}|{z25,zq} is impossible (L2).  So (up to naming) za ~ z25, zb ~ zq:
 3 v(x') = E and v(x') = v(x).
 v(x) = v(F_*/t at z=R) and F_*/t(R) = G1(R,R) + beta Gb(R,R) + eps G0(R,R),
 G1(R,R) = 12(R-25)^2(R^2+25) L_+ L_-  has valuation exactly e                    [G1RR]
 the other two terms have valuation > 2e.  Hence v(x) = v(x') = e, E = 3e, and
 v(b) = v(beta) - 3e < 0 forces 2e < v(beta) < 3e, i.e. Btil := beta/u^2 has 0 < v(Btil) < e.
 Second order.  With x0 = z1(R) - R, x0' = z2(R) + 25/R the beta = eps = 0 values
 (z1, z2 the roots of the quadratic factor of G1(R, z), z1 z2 = -25 exactly)        [quad]
 one has x0' = 25 x0/(z1 R) exactly, ord_u x0 = 1                                   [c_unit]
 x'^2 = x0'^2 (1 + (a2/c^2) Btil) (1 + O(u)),  x^2 = x0^2 (1 + O(u)),
 a2 = -4 Gb(r,r')/(C H(r')) a unit                                                  [a2]
 (O(u) = terms of valuation >= e; eps/u^2 has valuation e, beta/u valuation > e).
 Equating h(zb) = h(zq) via L2 and multiplying by x^3:
   s (z1 R/25)^3 (1 + (a2/c^2) Btil)^(-3/2) * B_q(zq)/B'(zb) = 1 + O(u),  s = +-1.
 The char-0 constant identity (r^2/25)^6 = (B'(r')/B_q(r))^2 holds EXACTLY in Q(sqrt 41)
                                                                                    [exact_identity]
 For the sign with s (r^2/25)^3 B_q/B' = -1 the equation reads -2 = O(u): impossible.
 For the other sign it reads  -(3 a2/(2c^2)) Btil + O(Btil^2) = O(u),
 impossible because v(Btil) < e.  Contradiction.  Hence v(t/b) >= -2e.  In the regime
 v(t) >= v(b) trivially v(t/b) >= 0.  The scaled Ferrari cubic gives v(tau_sigma/t) >= 0 in
 the t-dominant regime, so the same bound holds for tau_sigma/b.            QED
 Gain: by Prop. 2.1 the reduction of g is u^2 * N~/(D0 E~_v); the engine below shows order 0 on
 both branches of each node and dim(A_c[g]/A_c) = 1 = delta per geometric point.
"""
import sys, json, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
import sympy as sp
from p4_lemmas import fstar_symbolic, z, R, b, t
from p4_common import P

OUT = str(Path(__file__).resolve().parent / "certs" / "T1_Lpm_cert.json")


def modp_unit_in_Q41(x):
    """x in Q(sqrt41) is a p-adic unit iff its norm is (41 is a non-square mod p)."""
    x = sp.nsimplify(sp.expand(x))
    a, bb = sp.Rational(0), sp.Rational(0)
    x = sp.expand(x)
    s41 = sp.sqrt(41)
    bb = sp.Rational(sp.expand(x).coeff(s41))
    a = sp.Rational(sp.expand(x - bb * s41))
    N = a * a - 41 * bb * bb
    num, den = sp.fraction(N)
    assert int(den) % P != 0
    return int(num) % P != 0, str(N)


def symbolic_checks():
    assert pow(41, (P - 1) // 2, P) == P - 1, "41 must be a non-square mod p"
    F, f, phi1, alpha = fstar_symbolic()
    Fs = sum(f[i] * z**i for i in range(5))
    G1 = sp.expand(sp.diff(Fs, t)); Gb = sp.expand(sp.diff(Fs, b)); G0 = sp.expand(Fs.subs({b: 0, t: 0}))
    assert sp.expand(Fs - (G0 + b * Gb + t * G1)) == 0
    Pz = lambda x: x**2 + 6 * x + 25
    Qz = lambda x: x**2 - 6 * x + 25
    out = {}
    # G1(R,R) and the quadratic factor, valid for all R
    assert sp.expand(G1.subs(z, R) - 12 * (R - 25)**2 * (R**2 + 25) * (R**2 + 8 * R - 25) * (R**2 - 8 * R - 25)) == 0
    quad = (R**2 - 25) * z**2 - 64 * R * z - 25 * R**2 + 625
    assert sp.expand(G1 - 12 * (R - 25) * (z - 25) * (R * z + 25) * quad) == 0
    assert sp.cancel(sp.Poly(quad, z).coeff_monomial(1) / sp.Poly(quad, z).coeff_monomial(z**2) + 25) == 0  # z1 z2 = -25
    assert sp.expand(R**2 * quad.subs(z, -25 / R) + 25 * (R**4 - 114 * R**2 + 625)) == 0
    out["G1RR"] = "G1(R,R) = 12 (R-25)^2 (R^2+25) L_+ L_-  (exact)"
    out["quad"] = "G1 = 12(R-25)(z-25)(Rz+25)quad,  z1 z2 = -25,  R^2 quad(R,-25/R) = -25 L_+L_-  (exact)"
    for name, sg in (("L+", 1), ("L-", -1)):
        rec = {}
        r = sp.solve(R**2 + sg * 8 * R - 25, R)[0]
        rp = sp.simplify(-25 / r)
        Cc = 12 * r * (r - 25) * (r**2 - 25)
        assert sp.simplify(sp.expand(G1.subs(R, r) - Cc * (z - 25) * (z - r) * (z - rp)**2)) == 0
        rec["G1_factor"] = True
        units = {}
        units["lead C = 12 r (r-25)(r^2-25)"] = Cc
        pts = {"r": r, "r'": rp, "25": sp.Integer(25)}
        for a1, x1 in pts.items():
            for a2_, x2 in pts.items():
                if a1 < a2_:
                    units[f"{a1}-{a2_}"] = x1 - x2
        for a1 in ("r", "r'"):
            x1 = pts[a1]
            units[f"{a1} (not 0)"] = x1
            units[f"P({a1})"] = Pz(x1)
            units[f"Q({a1})"] = Qz(x1)
            units[f"{a1}-25"] = x1 - 25
        units["r^2+25"] = r**2 + 25
        units["L_other(r)"] = r**2 - sg * 8 * r - 25
        units["L'(r) = 2r +- 8"] = 2 * r + sg * 8
        units["dquad/dz(r,r) = 2r(r^2-57)"] = 2 * r * (r**2 - 57)
        GbRp = sp.simplify(Gb.subs(R, r).subs(z, rp))
        units["Gb(r,r') (a2 numerator)"] = GbRp
        H_rp = sp.simplify(12 * r * (r - 25) * (r**2 - 25) * (rp - 25) * (rp - r))
        a2 = sp.simplify(-4 * GbRp / H_rp)
        units["a2 = -4 Gb(r,r')/(C H(r'))"] = a2
        # cofactors of the reduced scaled phase K (z-r)^2 (z-r')^2/(z P Q)
        K = -12 * r * (r**2 - 25) / (Pz(r) * Qz(r))
        Bq = sp.simplify(K * (r - rp)**2 / (r * Pz(r) * Qz(r)))
        Bp = sp.simplify(K * (rp - r)**2 / (rp * Pz(rp) * Qz(rp)))
        units["B_q(r)"] = Bq
        units["B'(r')"] = Bp
        psi25 = sp.simplify(K * (25 - r)**2 * (25 - rp)**2 / (25 * Pz(25) * Qz(25)))
        units["psi(25)"] = psi25
        # check the reduced scaled phase formula: (z-r) G1(r,z)/(k_r Omega) == K (z-r)^2(z-r')^2/(zPQ)
        kr = (r - 25) * Pz(r) * Qz(r)
        Om = z * Pz(z) * Qz(z) * (25 - z)
        assert sp.simplify((z - r) * Cc * (z - 25) * (z - r) * (z - rp)**2 / (kr * Om) - K * (z - r)**2 * (z - rp)**2 / (z * Pz(z) * Qz(z))) == 0
        rec["reduced_phase"] = "K (z-r)^2 (z-r')^2 / (z P Q),  K = -12 r (r^2-25)/(P(r)Q(r))"
        rec["units"] = {}
        for k, x in units.items():
            ok, N = modp_unit_in_Q41(x)
            assert ok, f"{name}: {k} is not a unit"
            rec["units"][k] = {"value": str(sp.nsimplify(sp.expand(x))), "norm": N, "unit_mod_p": ok}
        # exact char-0 identity of the leading L2 constants
        lhs = sp.expand((r**2 / 25)**6)
        rhs = sp.expand(sp.simplify((Bp / Bq)**2))
        assert sp.simplify(lhs - rhs) == 0, "leading identity fails"
        s0 = sp.simplify((r**2 / 25)**3 * Bq / Bp)
        assert s0 in (1, -1)
        rec["exact_identity"] = {"(r^2/25)^6 == (B'(r')/B_q(r))^2": True, "sign (r^2/25)^3 B_q/B'": int(s0)}
        out[name] = rec
    return out


def engine_checks():
    from p4_places import enumerate_centres, centre_delta, build_centre, base_elements, span_gain, WID
    from p4_inspect import branch_orders, orders_nonneg
    res = {}
    for name, h in (("L+", [P - 25, 8, 1]), ("L-", [P - 25, P - 8, 1])):
        prec = min(WID, 2 + 260)
        F, data, cs = enumerate_centres(h, prec)
        cb = [c for c in cs if c["kind"] == "binf"]
        assert len(cb) == 1
        c = cb[0]
        tr = lambda r_: c["F2"].RX(c["emb_p"](r_).coeffs()[:prec])
        rows = [tr(r_) for r_ in data[0][::-1]]
        d0c, br, D = centre_delta(c["F2"], rows, c["mu"], prec)
        cp = min(prec, 6 * d0c + 4 * c["mu"] + 60)
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        kp = 2 * d0c + 6
        te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
        g = C.mul(te, C.u_pow(2))
        g2 = C.mul(se, C.u_pow(2))
        o_t = branch_orders(C, te, E_sh, c["mu"], 40)
        o_g = branch_orders(C, g, E_sh, c["mu"], 40)
        o_g2 = branch_orders(C, g2, E_sh, c["mu"], 40)
        assert o_t == [-2, -2], o_t                  # Codex: t/b itself is non-integral
        assert orders_nonneg(o_g) and orders_nonneg(o_g2)
        gain = span_gain(C, [g, g2], d0c, kp)
        gain_g = span_gain(C, [g], d0c, kp)
        geo = F.deg * c["d_res"]
        assert gain == d0c == 1 and gain_g == 1
        res[name] = {"h": h, "mu": c["mu"], "delta_per_point": d0c, "geom_points": geo,
                     "branches": [list(x) for x in br], "order_t/b": o_t, "order_u^2 t/b": o_g,
                     "order_u^2 tau/b": o_g2, "gain_per_point[u^2 t/b]": gain_g,
                     "gain_per_point[u^2 t/b, u^2 tau/b]": gain, "units_proved": geo * gain}
    return res


def main():
    cert = {"task": "T5/Target1", "prime": P,
            "lemma": "v(t/b) >= -2 v(L_pm) at every centred valuation over (L_pm = 0, b = inf); generator L_pm^2 t/b",
            "symbolic": symbolic_checks(), "engine": engine_checks()}
    cert["units_proved_total"] = sum(v["units_proved"] for v in cert["engine"].values())
    assert cert["units_proved_total"] == 4
    me = open(__file__, "rb").read()
    cert["script_sha256"] = hashlib.sha256(me).hexdigest()
    json.dump(cert, open(OUT, "w"), indent=1, sort_keys=True)
    print(json.dumps({k: v for k, v in cert.items() if k != "symbolic"}, indent=1))


if __name__ == "__main__":
    main()
