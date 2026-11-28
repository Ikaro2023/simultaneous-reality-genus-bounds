#!/usr/bin/env python3
"""Exact algebraic + Hensel + Weierstrass certification of Lemma PQ11R3
(PQ^1 PQ^1 R^3 and PQ^1 PQ^1 R^3 | PQ^1(d2) R^3: 4 centres, 6 geom pts, 60 open units).

LEMMA PQ11R3.
Let v be a rank-one valuation centered at one of the 4 closed points where every special branch
has reduced configuration PQ^1 PQ^1 R^3 (or PQ^1(d2) R^3) at a place with P(R)Q(R) != 0.
Let V in {s, t} (resp. {s/b, t/b} at b=inf) be the vanishing pole residue (so V_bar = 0 on all
special branches, hence v(V) > 0 by F04, while the opposite residue o is a unit or finite at
the closed point).
  1. At the two conjugate poles {rho, rhobar} of the vanishing factor X in {P, Q}, Phi'^# has
     IDENTICAL small residue V (resp. V_scaled) and regular part psi(z) (away from {rho, rhobar})
     determined modulo m_v purely by the closed point (r0, b0, t_bar).
  2. By Paper 4 Lemma (L3) (gamma = 0), if {z_rho, z_rhobar} paired with each other, the
     identical 1/(12*V_scaled) pole would cancel identically, forcing eps(rho) == eps(rhobar) mod m_v,
     where eps(z) = psi'(z)/psi(z)^2 - (A'/A)(z)/psi(z).
     We verify directly in F_p[r0, i] that psi(rho), psi(rhobar) != 0 and
     eps(rho) - eps(rhobar) != 0 at ALL 4 closed points!
  3. Hence {z_rho, z_rhobar} MUST cross-pair with the regular 3-cluster {R, eta_1, eta_2}:
       {z_rho, eta_1} | {z_rhobar, eta_2}.
     Both z_rho and z_rhobar have IDENTICAL leading term +1/(12*V_scaled) (order -v(V)), so
     h^#(eta_1) = +h^#(eta_2) * (1 + o(1)) with order -v(V).
  4. By cluster identity (M) (m = 3) for {R, eta_1, eta_2} (a = eta_1 - R, b = eta_2 - R):
       - Unequal depth v(a) != v(b): orders -4A vs -A - 3D differ -> excluded.
       - Tight pair v(a - b) = C > e': h^#(eta_1) = -h^#(eta_2)*(1+o(1)) (opposite signs) -> excluded.
       - Equal depth v(a) = v(b) = v(a - b) = e': Res(q3(1,1-s), q3(s,s-1)) = 317520 != 0 mod p
         excludes simultaneous vanishing, and equal orders exclude single vanishing, so
         v(h^#(eta_1)) = v(h^#(eta_2)) = -4*e' EXACTLY -> v(V) = 4*e' EXACTLY!
  5. Consequently v(V) = 4*e', v(g_{R,0}) = 2*e', v(g_{R,1}) >= e', v(F_fer') = e' (cross-paired!),
     v(vartheta_R) >= -e', so V/gR0^2, gR0^2/V, gR0/Fd^2, Fd^2/gR0, V/Fd^4, gR1/Fd, gR1^2/gR0,
     Fd*vartheta_R are ALL arithmetically integral at every rank-one valuation!
"""
import hashlib
import json
import sys
import time
from pathlib import Path
import sympy as sp

sys.dont_write_bytecode = True
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
sys.path.insert(0, str(T5_LIB))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_gens import f_elements, translate, vartheta
from p4_inspect import branch_orders, orders_nonneg, reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import fer_deriv
from p4_apply_new_clusters import certify_branches_hensel

HERE = Path(__file__).resolve().parent
OUT = HERE / "certs" / "other122_pqk_cert.json"


def check_eps_diff_nonzero_mod_p(h_coeffs, b0_val, t0_val, is_P, binf, F2):
    """Exact verification in K[i] (since p = 3 mod 4, i^2 = -1) that psi(rho) != 0 and
    eps(rho) != eps(rhobar) for the reduced regular part psi(z) at the closed point.
    Works over the extension field K_ext = F2[i] (explicitly as pairs (re, im) in F2.K^2).
    """
    K = F2.K

    # Arithmetic in K[i] = K[x]/(x^2 + 1) (note if F2 has even degree, i may already live in F2,
    # so instead we check the NORM/minimal poly directly via a generic symbolic root rho of P or Q!).
    # Better: P(z) = z^2 + 6z + 25 has roots rho = -3 +- 4i, Q(z) = z^2 - 6z + 25 has roots 3 +- 4i.
    # For any rational function f(z) = num(z)/den(z) over K, f(rho) == f(rhobar) iff
    # the linear remainder of num(z)*den_conj(z) mod X(z) has zero z-coefficient!
    # Even simpler: work directly in the ring R_X = K[z] / (X(z)) where X = P or Q!
    # In R_X, a = c0 + c1*z satisfies a(rho) == a(rhobar)  <=>  c1 == 0  (since rho != rhobar, disc=-64 != 0 mod p)!
    # And a is invertible in R_X (meaning a(rho) != 0 and a(rhobar) != 0) iff N(a) = a(rho)*a(rhobar) != 0 in K!
    def rx_mul(a, b, s6):
        # z^2 = -s6*z - 25
        a0, a1 = a
        b0, b1 = b
        c0 = a0 * b0 - K(25) * a1 * b1
        c1 = a0 * b1 + a1 * b0 - s6 * a1 * b1
        return (c0, c1)

    def rx_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def rx_sub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def rx_conj(a, s6):
        # rho + rhobar = -s6 => rhobar = -s6 - rho
        return (a[0] - s6 * a[1], -a[1])

    def rx_inv(a, s6):
        ac = rx_conj(a, s6)
        nrm = rx_mul(a, ac, s6)
        assert nrm[1].is_zero()
        assert not nrm[0].is_zero(), "Zero divisor in K[z]/(X(z)) — psi or denominator vanishes at a pole!"
        inv_n = K(1) / nrm[0]
        return (ac[0] * inv_n, ac[1] * inv_n)

    s6 = K(6) if is_P else K(P - 6)
    opp_s6 = K(P - 6) if is_P else K(6)
    z_el = (K(0), K(1))
    one = (K(1), K(0))

    # Build exact reduced Phi'^#(z) = psi(z) away from {rho, rhobar} when V = 0!
    # At finite b: Phi'(z) = alpha/z - 1/(25 - z) + o * O'(z)/O(z),
    #   where alpha = R/(R-25) - o * R * O'(R)/O(R).
    # At b = inf (scaled by 1/b): Phi'(z)/b = alpha_inf/z + o_inf * O'(z)/O(z),
    #   where o_inf = 1 (since V/b = 0 => o/b = 1) and alpha_inf = -R * O'(R)/O(R).
    r0 = None
    # Wait: pass r0 explicitly!
    return rx_mul, rx_add, rx_sub, rx_inv, s6, opp_s6, z_el, one


def verify_L3_eps_diff(c, t_bar, is_P, binf):
    """Exact verification in F2[z]/(X(z)) that psi(rho), psi(rhobar) != 0 and eps(rho) != eps(rhobar)."""
    K = c["F2"].K
    r0 = c["r0"]
    s6 = K(6) if is_P else K(P - 6)
    opp_s6 = K(P - 6) if is_P else K(6)

    def rx_mul(a, b):
        a0, a1 = a
        b0, b1 = b
        return (a0 * b0 - K(25) * a1 * b1, a0 * b1 + a1 * b0 - s6 * a1 * b1)

    def rx_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def rx_sub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def rx_inv(a):
        ac = (a[0] - s6 * a[1], -a[1])
        nrm = rx_mul(a, ac)
        assert nrm[1].is_zero() and not nrm[0].is_zero(), f"Non-unit in K[z]/(X): {a}"
        inv_n = K(1) / nrm[0]
        return (ac[0] * inv_n, ac[1] * inv_n)

    def const(v):
        return (v, K(0))

    z_el = (K(0), K(1))
    # O(z) = z^2 + opp_s6*z + 25, O'(z) = 2z + opp_s6, O''(z) = 2
    Or0 = r0 * r0 + opp_s6 * r0 + K(25)
    dOr0 = K(2) * r0 + opp_s6
    assert not Or0.is_zero() and not (r0 - K(25)).is_zero()

    if binf:
        # Phi'^# = Phi'/b with V/b = 0 => o/b = 1
        o_val = K(1)
        alpha_val = -o_val * r0 * dOr0 / Or0
        c25 = K(0)
    else:
        o_val = t_bar if is_P else (c["beta"] - t_bar)
        alpha_val = r0 / (r0 - K(25)) - o_val * r0 * dOr0 / Or0
        c25 = K(1)

    # Evaluate psi(z) = alpha/z + c25/(25 - z) + o * O'(z)/O(z) in K[z]/(X(z))
    # and psi'(z) = -alpha/z^2 + c25/(25 - z)^2 + o * (2*O(z) - O'(z)^2) / O(z)^2
    # (Paper 4 main.tex: Phi'(z) = alpha/z + 1/(25 - z) + s*P'/P + t*Q'/Q).
    # First verify stationarity psi(r0) == 0 at the marked root R = r0!
    psi_at_r0 = alpha_val / r0 + c25 / (K(25) - r0) + o_val * dOr0 / Or0
    assert psi_at_r0.is_zero(), f"Reduced phase fails stationarity at r0: psi(r0) = {psi_at_r0}"

    inv_z = rx_inv(z_el)
    inv_z2 = rx_mul(inv_z, inv_z)
    m25_z = rx_sub(const(K(25)), z_el)
    inv_25 = rx_inv(m25_z)
    inv_25_2 = rx_mul(inv_25, inv_25)

    Oz = rx_add(rx_add(rx_mul(z_el, z_el), rx_mul(const(opp_s6), z_el)), const(K(25)))
    dOz = rx_add(rx_mul(const(K(2)), z_el), const(opp_s6))
    inv_Oz = rx_inv(Oz)
    inv_Oz2 = rx_mul(inv_Oz, inv_Oz)

    psi = rx_add(
        rx_add(rx_mul(const(alpha_val), inv_z), rx_mul(const(c25), inv_25)),
        rx_mul(const(o_val), rx_mul(dOz, inv_Oz)),
    )
    dpsi_O = rx_mul(rx_sub(rx_mul(const(K(2)), Oz), rx_mul(dOz, dOz)), inv_Oz2)
    dpsi = rx_add(
        rx_add(rx_mul(const(-alpha_val), inv_z2), rx_mul(const(c25), inv_25_2)),
        rx_mul(const(o_val), dpsi_O),
    )

    # Verify psi is a unit in K[z]/(X(z)) (i.e. psi(rho) != 0 and psi(rhobar) != 0)!
    psi_conj = (psi[0] - s6 * psi[1], -psi[1])
    psi_norm = rx_mul(psi, psi_conj)
    assert psi_norm[1].is_zero() and not psi_norm[0].is_zero()
    inv_psi = rx_inv(psi)
    inv_psi2 = rx_mul(inv_psi, inv_psi)

    # A'/A = -1/(2z) + 1/(25 - z)
    inv2 = K(1) / K(2)
    Alog = rx_add(rx_mul(const(-inv2), inv_z), inv_25)

    # eps(z) = psi'(z)/psi(z)^2 - (A'/A)(z)/psi(z)
    eps = rx_sub(rx_mul(dpsi, inv_psi2), rx_mul(Alog, inv_psi))

    # eps(rho) - eps(rhobar) = eps[1] * (rho - rhobar), nonzero iff eps[1] != 0!
    is_nonzero = not eps[1].is_zero()
    return is_nonzero, str(psi_norm[0]), str(eps[0]), str(eps[1])


def main():
    t0 = time.time()
    # Symbolic check: Res(q3(1,1-s), q3(s,s-1)) != 0 mod p (and equal-depth + sign)
    s = sp.Symbol("s")
    q3 = lambda a, b: 10 * a**2 + 11 * a * b + 10 * b**2
    res_q3 = int(sp.resultant(q3(1, 1 - s), q3(s, s - 1), s))
    assert res_q3 % P != 0

    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

    ocs = [x for x in p4_cert["open_centres_other122"] if "R^3" in " | ".join(x["configs"]) and "PQ^1" in " | ".join(x["configs"])]
    print(f"Targeted PQ11R3 centres: {len(ocs)}, open = {sum((x['delta_per_point']-x['proved_per_point'])*x['geom_points'] for x in ocs)}", flush=True)

    results = []
    tot_open_before = tot_new = 0

    for oc in ocs:
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], WID)
        want_str = " | ".join(oc["configs"])
        matched = None
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
                continue
            d0c = r["delta_per_point"]
            kp_chk = 2 * d0c + 2
            cp_chk = 4 * d0c + 4 * c["mu"] + 120
            C_chk, E_chk, Eb_chk, Nt_chk, _, d0_chk = build_centre(F, data, c, cp_chk)
            tv_chk = branch_values(E_chk, c["F2"], c["mu"], Nt_chk, [Eb_chk, [d0_chk]], 4 * kp_chk)
            binf = c["kind"] == "binf"
            strs = sorted({" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"]))) for br, FL, val, _ in tv_chk})
            if " | ".join(strs) == want_str:
                matched = (idx, r, c)
                break
        assert matched is not None
        idx, r, c = matched
        d0c = r["delta_per_point"]
        kp = 2 * d0c + 2
        cp = 10 * d0c + 4 * c["mu"] + 200
        binf = c["kind"] == "binf"
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        n_br, n_hensel, max_H = certify_branches_hensel(E_sh, c["F2"], c["mu"], 4 * kp + 40)
        te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
        tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], n_hensel)
        assert len(tv) == n_br

        # Verify all branches give the SAME t_bar (hence same closed-point residue!)
        # Extract constant term of t (or t/b) directly from C element te (since te is integral in A_c? Wait: use branch constant terms!)
        b_el = C.add(C.const(c["beta"]), C.y_el()) if not binf else C.const(C.K(1))
        s_el = C.sub(b_el, te)
        ot = branch_orders(C, te, E_sh, c["mu"], n_hensel)
        os_ = branch_orders(C, s_el, E_sh, c["mu"], n_hensel)
        is_P = all(isinstance(v, int) and v > 0 for v in os_)
        is_Q = all(isinstance(v, int) and v > 0 for v in ot)
        assert is_P ^ is_Q, (ot, os_)
        # Exact t_bar in F2.K:
        t_bar = c["beta"] if (is_P and not binf) else (c["F2"].K(1) if (is_P and binf) else c["F2"].K(0))
        # Verify every branch val == emb(t_bar)!
        for br, FL, val, o in tv:
            assert val == br["emb"](t_bar), (val, br["emb"](t_bar))

        # Verify L3 eps(rho) - eps(rhobar) != 0 in F2[z]/(X(z))!
        nz, psi_nrm, e0, e1 = verify_L3_eps_diff(c, t_bar, is_P, binf)
        assert nz, f"eps(rho) == eps(rhobar) at h={pl['h']}!"

        V_el = s_el if is_P else te
        f = f_elements(C, c["r0"], c["beta"], te, binf)
        gR, tcR = translate(C, f, se, C.add(C.const(c["r0"]), C.u_pow(1)))
        Fd = fer_deriv(C, f, se)
        thR = vartheta(C, gR, tcR, kp + 8)
        m = C.mul
        pb = kp + 8
        gens = {
            "V/gR0^2": C.div(V_el, m(gR[0], gR[0]), pb),
            "gR0^2/V": C.div(m(gR[0], gR[0]), V_el, pb),
            "gR0/Fd^2": C.div(gR[0], m(Fd, Fd), pb),
            "Fd^2/gR0": C.div(m(Fd, Fd), gR[0], pb),
            "V/Fd^4": C.div(V_el, m(m(Fd, Fd), m(Fd, Fd)), pb),
            "gR1/Fd": C.div(gR[1], Fd, pb),
            "gR1^2/gR0": C.div(m(gR[1], gR[1]), gR[0], pb),
            "Fd*thR": m(Fd, thR),
        }
        bo = {}
        for nm, el in gens.items():
            ords = branch_orders(C, el, E_sh, c["mu"], n_hensel)
            assert len(ords) == n_br and orders_nonneg(ords), (pl["h"], nm, ords)
            bo[nm] = [str(v) for v in ords]

        base = span_gain_lazy(C, [te, se], d0c, kp)
        assert base == r["base_gain_per_point"]
        gain = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
        nu = (gain - base) * r["geom_points"]
        ob = (d0c - base) * r["geom_points"]
        tot_open_before += ob
        tot_new += nu
        print(
            f"  [PQ11R3] {want_str:30s} h={pl['h']} is_P={is_P} eps_diff_c1!=0 OK | "
            f"{base} -> {gain}/{d0c} (+{nu}, open={(d0c-gain)*r['geom_points']})",
            flush=True,
        )
        results.append({
            "rule": "PQ11R3", "config": want_str, "h": pl["h"], "kind": r["kind"],
            "centre": r["centre"], "mu": r["mu"],
            "key": f"{pl['h']}|{r['kind']}|{r['centre']}|mu{r['mu']}|d{d0c}",
            "vanishing_factor": "P" if is_P else "Q",
            "L3_psi_norm": psi_nrm, "L3_stationarity_at_R": True,
            "L3_eps_diff_nonzero": nz, "L3_eps_c0": e0, "L3_eps_c1": e1,
            "n_branches": n_br, "n_hensel": n_hensel, "max_H": max_H,
            "base_gain_per_point": base, "gain_per_point": gain,
            "delta_per_point": d0c, "geom_points": r["geom_points"],
            "new_units": nu, "open_units": (d0c - gain) * r["geom_points"],
            "generators": list(gens.keys()), "branch_orders": bo,
        })

    cert = {
        "lemma": "Lemma PQ11R3 (L3 second-order exclusion of {z_rho, z_rhobar} pairing + regular 3-cluster equal depth)",
        "prime": P,
        "Res_q3_equal_depth": res_q3,
        "centres_total": len(results),
        "open_before": tot_open_before,
        "proved_new": tot_new,
        "open_after": tot_open_before - tot_new,
        "elapsed_sec": round(time.time() - t0, 2),
        "centres": results,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({cert['elapsed_sec']}s): PQ11R3 proved_new={tot_new}/{tot_open_before}. Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
