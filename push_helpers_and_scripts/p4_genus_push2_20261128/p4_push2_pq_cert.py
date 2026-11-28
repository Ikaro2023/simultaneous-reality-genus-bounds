#!/usr/bin/env python3
"""Production certification for ALL 58 PQ = 0 centers in Paper 4 Exact Genus Push-2.

Combines frozen T5 base (3,192), Push-1 Theorem PQ-All (+1,040 -> 4,232), and ALL 13 new
all-valuation Push-2 theorems/lemmas on the rescaled quartic F_*/pi (resp. F_*/(b*pi)):
  - PQ-1  (d=66,  rho^3 rhobar^1 reg^1):            2 centres, +112 / 112 (open=0)
  - PQ-2  (d=36,  rho^2 rhobar^1 reg^2):            4 centres,  +96 /  96 (open=0)
  - PQ-3  (d=63,  rho^1 rhobar^3 reg^1):            2 centres,  +60 /  60 (open=0)
  - PQ-4  (d=20,  rho^1 rhobar^1 reg^3):            6 centres,  +48 /  48 (open=0)
  - PQ-5  (d=6,   rho^1 rhobar^2 reg^2):            4 centres,  +16 /  16 (open=0)
  - PQ-6  (d=1,   rho^2 rhobar^1 reg^1 reg^1):      6 centres,  +32 /  32 (open=0)
  - PQ-7  (d=1,   rho^1 rhobar^2 reg^1 reg^1):      6 centres,  +32 /  32 (open=0)
  - PQ-8  (d=2,   rho^1 rhobar^1 {0,inf}^2 reg^1):  4 centres,   +8 /   8 (open=0)
  - PQ-9  (d=1,   rho^2 rhobar^1 {0,inf}^1 reg^1):  4 centres,   +8 /   8 (open=0)
  - PQ-10 (d=2,   rho^1 rhobar^2 {0,inf}^1 reg^1):  4 centres,   +8 /   8 (open=0)
  - PQ-11 (d=180, rho^2 rhobar^2 reg^1):            2 centres, +144 / 156 (open=12)
  - PQ-b0 (d=404, b=0; v(o)=v(V)>=e):               2 centres,  +16 /  36 (open=20)
  - PQ-inf(d=326, b=inf; v(1/b)=v(V/b)>=e):         2 centres,   +8 /  12 (open=4)
  (Plus 10 already-closed centers from T5/Push-1: 2 R0 + 8 d=1.)
Total over PQ=0: 4,232 -> 4,820 / 4,856 (+588 disjoint over Push-1; 36 open!).

For EVERY ONE of the 58 centres:
  1. Strict F22 branch certification (residual E=0 mod s^n, n > 2H+1, primitive ramification,
     distinct Frobenius orbits, exact degree exhaustion).
  2. Nakayama layer check (dim_A codim == delta_tot AND dim_A_plus - dim_A == mu * F2.deg).
  3. Exact verification of the reduced rescaled cubic configuration on EVERY branch (F04 lying-over
     on the already-proved-integral finite subalgebra A_1 = A_c[t, tau_sigma, w, tau_sigma/pi]).
  4. Exact verification of base_pt (T5), pq1_pt (Push-1), and pq2_pt (Push-2), with pole-free
     checks and explicit precision tracking on every generator and every branch.
  5. Independent Weierstrass engine (p4_alg.span_gain_lazy) cross-checks on ALL 10 finite Push-2
     lemmas on BOTH P=0 and Q=0 (20 independent Weierstrass cross-checks total!).

Writes: certs/push2_pq_dvr_cert.json
"""
import hashlib
import json
import sys
import time
from pathlib import Path
from flint import fq_default_poly_ctx

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
T5_LIB = HERE.parent / "T5_paper4_genus_6631" / "lib"
PUSH1 = HERE.parent / "p4_genus_push_20261128"
sys.path.insert(0, str(T5_LIB))
sys.path.insert(0, str(HERE))
import flint
flint.ctx.threads = 1

from p4_common import P, CT
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_gens import f_elements, translate, vartheta, TRIP
from p4_alg import span_gain_lazy, PrecisionExhausted
from t5_gens import fer_deriv, disc_fstar, pair_invariants
from p4_push2_common import (
    NeedMore,
    order,
    branch_eval,
    local_rows,
    exact_quot,
    certify_branches_strict,
    verify_nakayama_layer,
    image_rank,
    eval_poly_in_u,
    translate_ser,
    invariants_ser,
    th_ser,
    run_f22_negative_selftest,
)

OUT = HERE / "certs" / "push2_pq_dvr_cert.json"
OUT.parent.mkdir(parents=True, exist_ok=True)


def reduced_cubic_tag(KL, rho, o_bar, w_bar, is_P, binf):
    """Return canonical tag string of the reduced cubic (F/pi) / X(z) mod m_v."""
    RX = fq_default_poly_ctx(KL)
    z = RX([KL(0), KL(1)])
    Pz = RX([KL(25), KL(6), KL(1)])
    Qz = RX([KL(25), KL(P - 6), KL(1)])
    W = Pz * Qz * RX([KL(25), KL(P - 1)])
    if is_P:
        Qp = rho * rho - KL(6) * rho + KL(25)
        dPp = KL(2) * rho + KL(6)
        dQp = KL(2) * rho - KL(6)
        dQz = RX([KL(P - 6), KL(2)])
        c0_pi = Qp * (rho * W + (rho - KL(25)) * z * Pz * Qz)
        cs_mod = -(rho - KL(25)) * Qp * rho * dPp * W
        ct_pi = (rho - KL(25)) * (Qp * z * Pz * dQz * RX([KL(25), KL(P - 1)]) - rho * dQp * W)
        q5 = (w_bar * cs_mod + ct_pi) if binf else (c0_pi + w_bar * cs_mod + o_bar * ct_pi)
        nat_poly, opp_poly = Pz, Qz
        rhobar = KL(P - 6) - rho
    else:
        Pp = rho * rho + KL(6) * rho + KL(25)
        dQp = KL(2) * rho - KL(6)
        dPp = KL(2) * rho + KL(6)
        dPz = RX([KL(6), KL(2)])
        c0_pi = Pp * (rho * W + (rho - KL(25)) * z * Pz * Qz)
        ct_mod = -(rho - KL(25)) * Pp * rho * dQp * W
        cs_pi = (rho - KL(25)) * (Pp * z * dPz * Qz * RX([KL(25), KL(P - 1)]) - rho * dPp * W)
        q5 = (w_bar * ct_mod + cs_pi) if binf else (c0_pi + w_bar * ct_mod + o_bar * cs_pi)
        nat_poly, opp_poly = Qz, Pz
        rhobar = KL(6) - rho
    assert not q5.is_zero()
    cub, rem = divmod(q5, nat_poly)
    assert rem.is_zero()
    tags = []
    if cub.degree() < 3:
        tags.append(("inf", 3 - cub.degree(), 1))
    for fac, m in cub.factor()[1]:
        if fac.degree() == 1:
            x = -fac[0] / fac[1]
            if x.is_zero():
                tg = "0"
            elif x == KL(25):
                tg = "25"
            elif x == rho:
                tg = "R(rho)"
            elif x == rhobar:
                tg = "rhobar"
            elif opp_poly(x).is_zero():
                tg = "oppPQ"
            else:
                tg = "reg"
            tags.append((tg, m, 1))
        else:
            tg = "oppPQ" if fac.gcd(opp_poly).degree() > 0 else "reg"
            tags.append((tg, m, fac.degree()))
    tags.sort()
    return " ".join(f"{a}^{m}" + (f"(d{d})" if d > 1 else "") for a, m, d in tags)


def classify_pq_rule(cub_set, binf, is_b_neg2, is_b0):
    if is_b_neg2:
        return "R0_closed", None
    if binf:
        allowed = {"25^1 R(rho)^1 reg^1", "25^1 reg^1 reg^1", "25^1 reg^1(d2)", "25^1 reg^1 rhobar^1", "25^1 reg^2", "25^2 reg^1"}
        assert cub_set.issubset(allowed), f"Unexpected binf cub_set: {cub_set}"
        return "PQ-inf", None
    if is_b0:
        allowed = {"0^1 oppPQ^1 oppPQ^1", "R(rho)^1 oppPQ^1 oppPQ^1", "inf^1 oppPQ^1 oppPQ^1", "oppPQ^1 oppPQ^1 rhobar^1", "oppPQ^1 oppPQ^2"}
        assert cub_set.issubset(allowed), f"Unexpected b=0 cub_set: {cub_set}"
        return "PQ-b0", None
    if cub_set == {"R(rho)^2 reg^1"}:
        return "PQ-1", None
    if cub_set == {"R(rho)^1 reg^2"}:
        return "PQ-2", None
    if cub_set == {"reg^1 rhobar^2"}:
        return "PQ-3", None
    if cub_set == {"reg^3"}:
        return "PQ-4", None
    if cub_set == {"reg^2 rhobar^1"}:
        return "PQ-5", None
    if cub_set in ({"R(rho)^1 reg^1(d2)"}, {"R(rho)^1 reg^1 reg^1"}):
        return "PQ-6", None
    if cub_set in ({"reg^1(d2) rhobar^1"}, {"reg^1 reg^1 rhobar^1"}):
        return "PQ-7", None
    if cub_set == {"0^2 reg^1"}:
        return "PQ-8", "0"
    if cub_set == {"inf^2 reg^1"}:
        return "PQ-8", "inf"
    if cub_set == {"0^1 R(rho)^1 reg^1"}:
        return "PQ-9", "0"
    if cub_set == {"R(rho)^1 inf^1 reg^1"}:
        return "PQ-9", "inf"
    if cub_set == {"0^1 reg^1 rhobar^1"}:
        return "PQ-10", "0"
    if cub_set == {"inf^1 reg^1 rhobar^1"}:
        return "PQ-10", "inf"
    if cub_set == {"R(rho)^1 reg^1 rhobar^1"}:
        return "PQ-11", None
    return "PQ1_already_closed", None


def build_pq2_branch_gens(rule, pm, is_P, rx, K, u, y, pi, V, o_s, w, tp, ft, r0, rb, k):
    """Build exact branch power-series generators for a Push-2 PQ=0 lemma, returning dict[name -> (series, prec)]."""
    if rule in ("R0_closed", "PQ1_already_closed"):
        return {}

    def qdiv(a, d):
        return exact_quot(a, d, k)

    if rule == "PQ-inf":
        return {
            "1/(b*pi)": qdiv(y, pi),
            "V=(V/b)*b": qdiv(V, y),
            "1/V": qdiv(y, V),
        }

    if rule == "PQ-b0":
        return {
            "o/pi": qdiv(o_s, pi),
            "b/pi": qdiv(y, pi),
            "o/V": qdiv(o_s, V),
            "V/o": qdiv(V, o_s),
            "b/V": qdiv(y, V),
        }

    gR, tcR = translate_ser(rx, K, ft, tp, rx([r0]) + u.truncate(k), k)
    grb, tcrb = translate_ser(rx, K, ft, tp, rx([rb]), k)
    Fd, Dc, I, J, tb, S = invariants_ser(rx, K, ft, tp, k)
    thR_n, thR_d = th_ser(rx, K, gR, tcR, k)
    thrb_n, thrb_d = th_ser(rx, K, grb, tcrb, k)
    pi2 = pi.mul_low(pi, k)
    pi3 = pi2.mul_low(pi, k)

    if rule == "PQ-1":
        return {
            "w/pi^2": qdiv(w, pi2),
            "pi^2/w": qdiv(pi2, w),
            "gR0/pi^2": qdiv(gR[0], pi2),
            "pi^2/gR0": qdiv(pi2, gR[0]),
            "gR1/pi": qdiv(gR[1], pi),
            "pi/gR1": qdiv(pi, gR[1]),
            "Fd/pi": qdiv(Fd, pi),
            "pi/Fd": qdiv(pi, Fd),
            "grb0/pi^3": qdiv(grb[0], pi3),
            "pi*thR": qdiv(pi.mul_low(thR_n, k), thR_d),
            "pi^3*thrb": qdiv(pi3.mul_low(thrb_n, k), thrb_d),
        }

    if rule == "PQ-2":
        Fd3 = Fd.mul_low(Fd, k).mul_low(Fd, k)
        inv2 = K(1) / K(2)
        neg_f3_f4, k_cr = qdiv(-ft[3], ft[4])
        # rho + rhobar = -6 (at P=0) or +6 (at Q=0), so 2*c_reg = -ft[3]/ft[4] - (rho + rhobar) = -ft[3]/ft[4] +- 6
        s6_const = K(6) if is_P else K(P - 6)
        c_reg = (inv2 * (neg_f3_f4 + rx([s6_const]))).truncate(k_cr)
        greg, _ = translate_ser(rx, K, ft, tp, c_reg, k_cr)
        return {
            "w/pi": qdiv(w, pi),
            "pi/w": qdiv(pi, w),
            "gR0/pi": qdiv(gR[0], pi),
            "grb0/pi^2": qdiv(grb[0], pi2),
            "Fd^3/pi^2": qdiv(Fd3, pi2),
            "pi^2/Fd^3": qdiv(pi2, Fd3),
            "pi*thR": qdiv(pi.mul_low(thR_n, k), thR_d),
            "pi^2*thrb": qdiv(pi2.mul_low(thrb_n, k), thrb_d),
            "greg0/Fd^2": exact_quot(greg[0], Fd.mul_low(Fd, k_cr), k_cr),
            "greg1/Fd": exact_quot(greg[1], Fd.truncate(k_cr), k_cr),
        }

    if rule == "PQ-3":
        Fd2 = Fd.mul_low(Fd, k)
        Pr, kPr = exact_quot(ft[4].mul_low(ft[4], k).mul_low(Dc, k), Fd2, k)
        g2_2 = grb[2].mul_low(grb[2], k)
        g2_3 = g2_2.mul_low(grb[2], k)
        return {
            "grb2*thrb": qdiv(grb[2].mul_low(thrb_n, k), thrb_d),
            "grb1/grb2^2": qdiv(grb[1], g2_2),
            "grb2^2/grb1": qdiv(g2_2, grb[1]),
            "pi/grb2^3": qdiv(pi, g2_3),
            "grb2^3/pi": qdiv(g2_3, pi),
            "grb1/grb2": qdiv(grb[1], grb[2]),
            "pi/grb1": qdiv(pi, grb[1]),
            "Fd/grb1": qdiv(Fd, grb[1]),
            "grb1/Fd": qdiv(grb[1], Fd),
            "Pr/Fd": exact_quot(Pr, Fd.truncate(kPr), kPr),
            "Fd/Pr": exact_quot(Fd.truncate(kPr), Pr, kPr),
            "tb/grb2": qdiv(tb, grb[2]),
        }

    if rule == "PQ-4":
        Fd2 = Fd.mul_low(Fd, k)
        Pr, kPr = exact_quot(ft[4].mul_low(ft[4], k).mul_low(Dc, k), Fd2, k)
        Pr2 = Pr.mul_low(Pr, kPr)
        tb2 = tb.mul_low(tb, k)
        tb4 = tb2.mul_low(tb2, k)
        return {
            "pi/Fd^2": qdiv(pi, Fd2),
            "Fd^2/pi": qdiv(Fd2, pi),
            "Pr/Fd": exact_quot(Pr, Fd.truncate(kPr), kPr),
            "Fd/Pr": exact_quot(Fd.truncate(kPr), Pr, kPr),
            "pi/Pr^2": exact_quot(pi.truncate(kPr), Pr2, kPr),
            "tb^2/Fd": qdiv(tb2, Fd),
            "tb^4/pi": qdiv(tb4, pi),
            "pi*thrb": qdiv(pi.mul_low(thrb_n, k), thrb_d),
        }

    if rule == "PQ-5":
        # Safe in BOTH equal-depth AND tight-pair regimes (NO pi^5/Fd^6!)
        inv2 = K(1) / K(2)
        c_reg, k_cr = qdiv(-inv2 * grb[3], grb[4])
        greg, _ = translate_ser(rx, K, grb, tcrb, c_reg, k_cr)
        pi5 = pi2.mul_low(pi2, k).mul_low(pi, k)
        Fd3 = Fd.mul_low(Fd, k).mul_low(Fd, k)
        Fd6 = Fd3.mul_low(Fd3, k)
        grb1_2 = grb[1].mul_low(grb[1], k)
        return {
            "grb1^2/pi": qdiv(grb1_2, pi),
            "pi/grb1^2": qdiv(pi, grb1_2),
            "grb1*thrb": qdiv(grb[1].mul_low(thrb_n, k), thrb_d),
            "Fd/grb1": qdiv(Fd, grb[1]),
            "Fd^6/pi^5": qdiv(Fd6, pi5),
            "greg0/grb1": exact_quot(greg[0], grb[1].truncate(k_cr), k_cr),
            "greg1/grb1": exact_quot(greg[1], grb[1].truncate(k_cr), k_cr),
        }

    if rule == "PQ-6":
        return {
            "w/pi": qdiv(w, pi),
            "gR0/pi": qdiv(gR[0], pi),
            "pi*thR": qdiv(pi.mul_low(thR_n, k), thR_d),
        }

    if rule == "PQ-7":
        return {
            "thrb": qdiv(thrb_n, thrb_d),
        }

    if rule == "PQ-8":
        gp = ft if pm == "0" else [ft[4], ft[3], ft[2], ft[1], ft[0]]
        th_n, th_d = th_ser(rx, K, gp, tp, k)
        return {
            "gp0/gp1": qdiv(gp[0], gp[1]),
            "gp1^2/(gp0*gp2)": qdiv(gp[1].mul_low(gp[1], k), gp[0].mul_low(gp[2], k)),
            "(gp0/gp1)*th": qdiv(gp[0].mul_low(th_n, k), gp[1].mul_low(th_d, k)),
            "gp0/pi": qdiv(gp[0], pi),
        }

    if rule == "PQ-9":
        gp0 = ft[0] if pm == "0" else ft[4]
        w3 = w.mul_low(w, k).mul_low(w, k)
        return {
            "w^3/pi": qdiv(w3, pi),
            "pi/w": qdiv(pi, w),
            "gp0/V": qdiv(gp0, V),
            "V/gp0": qdiv(V, gp0),
            "gR0/w": qdiv(gR[0], w),
            "w/gR0": qdiv(w, gR[0]),
        }

    if rule == "PQ-10":
        gp0 = ft[0] if pm == "0" else ft[4]
        Fd2 = Fd.mul_low(Fd, k)
        Fd4 = Fd2.mul_low(Fd2, k)
        return {
            "gp0/pi": qdiv(gp0, pi),
            "pi/gp0": qdiv(pi, gp0),
            "grb0/pi": qdiv(grb[0], pi),
            "grb1/Fd": qdiv(grb[1], Fd),
            "Fd/grb1": qdiv(Fd, grb[1]),
            "Fd^4/pi": qdiv(Fd4, pi),
            "pi/Fd^2": qdiv(pi, Fd2),
        }

    if rule == "PQ-11":
        grho, tcrho = translate_ser(rx, K, ft, tp, rx([r0]), k)
        thrho_n, thrho_d = th_ser(rx, K, grho, tcrho, k)
        V2 = V.mul_low(V, k)
        w3 = w.mul_low(w, k).mul_low(w, k)
        gR0_2 = gR[0].mul_low(gR[0], k)
        gR0_3 = gR0_2.mul_low(gR[0], k)
        gR0_4 = gR0_3.mul_low(gR[0], k)
        grb1_2 = grb[1].mul_low(grb[1], k)
        Dc2 = Dc.mul_low(Dc, k)
        Fd2 = Fd.mul_low(Fd, k)
        thrb_n2 = thrb_n.mul_low(thrb_n, k)
        thrb_d2 = thrb_d.mul_low(thrb_d, k)
        return {
            "w^3/pi": qdiv(w3, pi),
            "pi^3/w": qdiv(pi3, w),
            "gR0^3/pi": qdiv(gR0_3, pi),
            "w/gR0": qdiv(w, gR[0]),
            "pi/gR0": qdiv(pi, gR[0]),
            "V/gR0^2": qdiv(V, gR0_2),
            "gR0^4/V": qdiv(gR0_4, V),
            "gR0*thR": qdiv(gR[0].mul_low(thR_n, k), thR_d),
            "w*thrho": qdiv(w.mul_low(thrho_n, k), thrho_d),
            "grho0/w": qdiv(grho[0], w),
            "w/grho0": qdiv(w, grho[0]),
            "V/grb0": qdiv(V, grb[0]),
            "grb0/V": qdiv(grb[0], V),
            "V*thrb": qdiv(V.mul_low(thrb_n, k), thrb_d),
            "Dc/pi": qdiv(Dc, pi),
            "pi^2/Dc": qdiv(pi2, Dc),
            "Dc^2/V": qdiv(Dc2, V),
            "V/Dc": qdiv(V, Dc),
            "Dc/gR0": qdiv(Dc, gR[0]),
            "grb1^2/Dc": qdiv(grb1_2, Dc),
            "grb1^2/pi": qdiv(grb1_2, pi),
            "grb1^2/gR0": qdiv(grb1_2, gR[0]),
            "(V*thrb)^2/Dc": qdiv(V2.mul_low(thrb_n2, k), Dc.mul_low(thrb_d2, k)),
            "(V*thrb)^2/pi": qdiv(V2.mul_low(thrb_n2, k), pi.mul_low(thrb_d2, k)),
            "Pr": qdiv(ft[4].mul_low(ft[4], k).mul_low(Dc, k), Fd2),
            "V*grb1*thrb/Dc": qdiv(V.mul_low(grb[1], k).mul_low(thrb_n, k), Dc.mul_low(thrb_d, k)),
            "Fd*V*thrb/Dc": qdiv(Fd.mul_low(V, k).mul_low(thrb_n, k), Dc.mul_low(thrb_d, k)),
            "Fd*V/Dc": qdiv(Fd.mul_low(V, k), Dc),
            "grb1*V/Dc": qdiv(grb[1].mul_low(V, k), Dc),
            "w^4/Dc": qdiv(w3.mul_low(w, k), Dc),
            "V*pi*thrb/Dc": qdiv(V.mul_low(pi, k).mul_low(thrb_n, k), Dc.mul_low(thrb_d, k)),
            "pi*gR0/Dc": qdiv(pi.mul_low(gR[0], k), Dc),
        }

    raise ValueError(rule)


def weierstrass_pq2_gens(C, c, is_P, te, se, kp, rule, pm):
    """Build exact Weierstrass elements for independent span_gain_lazy cross-check on finite PQ-1..PQ-10."""
    K = C.K
    m = C.mul
    pb = kp + 12
    r0 = c["r0"]
    s6 = K(6) if is_P else K(P - 6)
    rb = (-s6) - r0
    pi = m(C.u_pow(1), C.add(C.const(K(2) * r0 + s6), C.u_pow(1)))
    b_el = C.add(C.const(c["beta"]), C.y_el())
    V = C.sub(b_el, te) if is_P else te
    w = C.div(V, pi, pb)
    tp = C.div(se, pi, pb)
    f = f_elements(C, r0, c["beta"], te, False)
    ft = [C.div(fi, pi, pb) for fi in f]
    gR, tcR = translate(C, ft, tp, C.add(C.const(r0), C.u_pow(1)))
    grb, tcrb = translate(C, ft, tp, C.const(rb))
    pi_inv = pair_invariants(C, ft, tp, kp)
    Fd, Pr, tb = pi_inv["Fd"], pi_inv["Pr"], pi_inv["tb"]
    thR = vartheta(C, gR, tcR, pb)
    thrb = vartheta(C, grb, tcrb, pb)
    pi2 = m(pi, pi)
    pi3 = m(pi2, pi)
    base_pq1 = [te, se, w, tp]

    if rule == "PQ-1":
        extra = [C.div(w, pi2, pb), C.div(pi2, w, pb), C.div(gR[0], pi2, pb), C.div(pi2, gR[0], pb),
                 C.div(gR[1], pi, pb), C.div(pi, gR[1], pb), C.div(Fd, pi, pb), C.div(pi, Fd, pb),
                 C.div(grb[0], pi3, pb), m(pi, thR), m(pi3, thrb)]
    elif rule == "PQ-2":
        Fd3 = m(m(Fd, Fd), Fd)
        c_reg = C.scal(C.add(C.div(C.scal(ft[3], K(P - 1)), ft[4], pb), C.const(s6)), K(1) / K(2))
        greg, _ = translate(C, ft, tp, c_reg)
        extra = [C.div(w, pi, pb), C.div(pi, w, pb), C.div(gR[0], pi, pb), C.div(grb[0], pi2, pb),
                 C.div(Fd3, pi2, pb), C.div(pi2, Fd3, pb), m(pi, thR), m(pi2, thrb),
                 C.div(greg[0], m(Fd, Fd), pb), C.div(greg[1], Fd, pb)]
    elif rule == "PQ-3":
        g2_2 = m(grb[2], grb[2])
        g2_3 = m(g2_2, grb[2])
        extra = [m(grb[2], thrb), C.div(grb[1], g2_2, pb), C.div(g2_2, grb[1], pb),
                 C.div(pi, g2_3, pb), C.div(g2_3, pi, pb), C.div(grb[1], grb[2], pb),
                 C.div(pi, grb[1], pb), C.div(Fd, grb[1], pb), C.div(grb[1], Fd, pb),
                 C.div(Pr, Fd, pb), C.div(Fd, Pr, pb), C.div(tb, grb[2], pb)]
    elif rule == "PQ-4":
        Fd2, Pr2, tb2 = m(Fd, Fd), m(Pr, Pr), m(tb, tb)
        extra = [C.div(pi, Fd2, pb), C.div(Fd2, pi, pb), C.div(Pr, Fd, pb), C.div(Fd, Pr, pb),
                 C.div(pi, Pr2, pb), C.div(tb2, Fd, pb), C.div(m(tb2, tb2), pi, pb), m(pi, thrb)]
    elif rule == "PQ-5":
        c_reg = C.div(C.scal(grb[3], K(P - 1)), C.scal(grb[4], K(2)), pb)
        greg, _ = translate(C, grb, tcrb, c_reg)
        pi5 = m(m(pi2, pi2), pi)
        Fd3 = m(m(Fd, Fd), Fd)
        grb1_2 = m(grb[1], grb[1])
        extra = [C.div(grb1_2, pi, pb), C.div(pi, grb1_2, pb), m(grb[1], thrb),
                 C.div(Fd, grb[1], pb), C.div(m(Fd3, Fd3), pi5, pb),
                 C.div(greg[0], grb[1], pb), C.div(greg[1], grb[1], pb)]
    elif rule == "PQ-6":
        extra = [C.div(w, pi, pb), C.div(gR[0], pi, pb), m(pi, thR)]
    elif rule == "PQ-7":
        extra = [thrb]
    elif rule == "PQ-8":
        gp = ft if pm == "0" else [ft[4], ft[3], ft[2], ft[1], ft[0]]
        thp = vartheta(C, gp, tp, pb)
        gp0_gp1 = C.div(gp[0], gp[1], pb)
        extra = [gp0_gp1, C.div(m(gp[1], gp[1]), m(gp[0], gp[2]), pb), m(gp0_gp1, thp), C.div(gp[0], pi, pb)]
    elif rule == "PQ-9":
        gp0 = ft[0] if pm == "0" else ft[4]
        extra = [C.div(m(m(w, w), w), pi, pb), C.div(pi, w, pb), C.div(gp0, V, pb), C.div(V, gp0, pb),
                 C.div(gR[0], w, pb), C.div(w, gR[0], pb)]
    elif rule == "PQ-10":
        gp0 = ft[0] if pm == "0" else ft[4]
        Fd2 = m(Fd, Fd)
        extra = [C.div(gp0, pi, pb), C.div(pi, gp0, pb), C.div(grb[0], pi, pb), C.div(grb[1], Fd, pb),
                 C.div(Fd, grb[1], pb), C.div(m(Fd2, Fd2), pi, pb), C.div(pi, Fd2, pb)]
    else:
        raise ValueError(rule)
    return base_pq1, base_pq1 + extra


def main():
    t0 = time.time()
    assert run_f22_negative_selftest() is True
    pl = json.load(open(CT / "places.json"))
    pq_places = [x for x in pl if x["m"] == 2548]
    assert len(pq_places) == 2
    p1_pq = json.load(open(PUSH1 / "certs" / "pq_all_dvr_cert.json"))
    p1_by_place = {x["place"]: {r["idx"]: r for r in x["centres"]} for x in p1_pq["places"]}

    grand_delta = grand_base = grand_pq1 = grand_pq2 = 0
    grand_new_over_p1 = 0
    by_rule_tot = {}
    out_places = []

    for x in pq_places:
        h = x["h"]
        is_P = (h == [25, 6, 1])
        tag = "P=0" if is_P else "Q=0"
        print(f"\n==================== {tag} (h={h}) ====================", flush=True)
        _, _, cs_init = enumerate_centres(h, 64)
        data_cache = {}

        def get_centres(prec):
            if prec not in data_cache:
                data_cache[prec] = enumerate_centres(h, prec)
            return data_cache[prec]

        place_delta = place_base = place_pq1 = place_pq2 = 0
        recs = []
        w_targets = {}  # rule -> (idx, pm, delta_pt, pq1_pt, pq2_pt)

        for idx in range(len(cs_init)):
            p1_r = p1_by_place[tag][idx]
            n = max(64, p1_r["n_used"])
            if p1_r["delta_pt"] in (6, 20, 36, 63, 66, 180) and n < 192:
                n = 192 if p1_r["delta_pt"] in (36, 180) else 128

            while True:
                _, data, cs = get_centres(n)
                c = cs[idx]
                F2 = c["F2"]
                K2 = F2.K
                binf = (c["kind"] == "binf")
                is_b_neg2 = (not binf) and (c["beta"] == K2(P - 2))
                is_b0 = (not binf) and c["beta"].is_zero()
                rows = local_rows(data, c, n)
                E, NT, NS, D = rows
                dE = [j * E[j] for j in range(1, len(E))]
                try:
                    brs, n_cert, H_list = certify_branches_strict(E, F2, c["mu"], min_n=n, max_n=n)
                    # Extract base + PQ-All series and cubic tags on all branches
                    cuts = [H - br["q_tot"] + 1 for br, H in zip(brs, H_list)]
                    fields = [br["F"] for br in brs]
                    br_data = []
                    cub_set = set()
                    for br, H, cut in zip(brs, H_list, cuts):
                        F = br["F"]
                        rx, K = F.RX, F.K
                        u, y, e = br["u_s"], br["y_s"], br["q_tot"]
                        Hp = branch_eval(dE, br, n)
                        avail = n - H
                        den = Hp.mul_low(branch_eval([D], br, n), avail)
                        hd = order(den)
                        if hd is None or avail <= hd:
                            raise NeedMore
                        k = avail - hd
                        if k < cut + 2 * e:
                            raise NeedMore
                        T, kT = exact_quot(branch_eval(NT, br, n).truncate(avail), den, avail)
                        S_tau, kS = exact_quot(branch_eval(NS, br, n).truncate(avail), den, avail)
                        if min(kT, kS) < cut:
                            raise NeedMore
                        r0 = br["emb"](c["r0"])
                        s6 = K(6) if is_P else K(P - 6)
                        rb = (-s6) - r0
                        pi_s = u.mul_low(rx([K(2) * r0 + s6]) + u, k).truncate(k)
                        if not binf:
                            b_s = rx([br["emb"](c["beta"])]) + y
                            V_s = (b_s - T).truncate(k) if is_P else T.truncate(k)
                            o_s = T.truncate(k) if is_P else (b_s - T).truncate(k)
                        else:
                            b_s = None
                            V_s = (rx([K(1)]) - T).truncate(k) if is_P else T.truncate(k)
                            o_s = T.truncate(k) if is_P else (rx([K(1)]) - T).truncate(k)

                        if is_b_neg2:
                            w_s = tau_pi = ft = None
                            k_min = min(kT, kS)
                        else:
                            w_s, kw = exact_quot(V_s, pi_s, k)
                            tau_pi, kt = exact_quot(S_tau, pi_s, k)
                            k_min = min(kw, kt)
                            if k_min < cut:
                                raise NeedMore
                            ow = order(w_s)
                            w_bar = w_s[0] if ow == 0 else K(0)
                            o_bar = o_s[0] if order(o_s) == 0 else K(0)
                            cub_set.add(reduced_cubic_tag(K, r0, o_bar, w_bar, is_P, binf))
                            ft = []
                            for A, Bc, Cc in TRIP:
                                A_s = eval_poly_in_u(K, rx, A, r0, u, e, k)
                                B_s = eval_poly_in_u(K, rx, Bc, r0, u, e, k)
                                C_s = eval_poly_in_u(K, rx, Cc, r0, u, e, k)
                                fi = (A_s.mul_low(y, k) + B_s + C_s.mul_low(T, k)).truncate(k) if binf else (A_s + B_s.mul_low(b_s, k) + C_s.mul_low(T, k)).truncate(k)
                                fti, kf = exact_quot(fi, pi_s, k)
                                ft.append(fti)
                                k_min = min(k_min, kf)
                            if k_min < cut:
                                raise NeedMore
                            ft = [el.truncate(k_min) for el in ft]
                            tau_pi = tau_pi.truncate(k_min)
                            w_s = w_s.truncate(k_min)
                            pi_s = pi_s.truncate(k_min)
                            V_s = V_s.truncate(k_min)
                            o_s = o_s.truncate(k_min)
                        br_data.append((br, H, hd, cut, rx, K, u, y.truncate(k_min), pi_s, V_s, o_s, w_s, tau_pi, ft, T, S_tau, r0, rb, k_min))

                    rule, pm = classify_pq_rule(cub_set, binf, is_b_neg2, is_b0)
                    extra_by_name = {}
                    extra_orders = {}
                    for tup in br_data:
                        br, H, hd, cut, rx, K, u, y_t, pi_s, V_s, o_s, w_s, tau_pi, ft, T, S_tau, r0, rb, k_min = tup
                        ex = build_pq2_branch_gens(rule, pm, is_P, rx, K, u, y_t, pi_s, V_s, o_s, w_s, tau_pi, ft, r0, rb, k_min)
                        for nm, (el, kel) in ex.items():
                            if kel < cut:
                                raise NeedMore(f"{rule} {nm}: {kel} < {cut}")
                            ov = order(el)
                            extra_orders.setdefault(nm, []).append(str(ov) if ov is not None else f">={kel}")
                            extra_by_name.setdefault(nm, []).append(el.truncate(cut))
                    break
                except NeedMore:
                    n *= 2
                    if n > 2048:
                        raise RuntimeError(f"Precision > 2048 at {tag} #{idx}")
                except RuntimeError as ex:
                    if "Strict branch certification failed" in str(ex):
                        n *= 2
                        if n > 2048:
                            raise
                    else:
                        raise

            # Plane delta + Nakayama layer check!
            delta_tot = p1_r["delta_tot"]
            dim_A, total_dim, _ = verify_nakayama_layer(brs, H_list, F2, c["mu"], delta_tot)
            delta_pt = delta_tot // F2.deg
            assert delta_pt == p1_r["delta_pt"]

            g_u = [d[6].truncate(d[3]) for d in br_data]
            g_y = [d[7].truncate(d[3]) for d in br_data]
            g_T = [d[14].truncate(d[3]) for d in br_data]
            g_S = [d[15].truncate(d[3]) for d in br_data]

            dim_base, _ = image_rank(cuts, fields, brs, [g_u, g_y, g_T, g_S], F2)
            base_tot = dim_base - dim_A
            assert base_tot == p1_r["base_tot"]
            base_pt = base_tot // F2.deg

            if is_b_neg2:
                pq1_tot = pq2_tot = base_tot
                pq1_pt = pq2_pt = base_pt
            else:
                g_w = [d[11].truncate(d[3]) for d in br_data]
                g_tp = [d[12].truncate(d[3]) for d in br_data]
                dim_pq1, _ = image_rank(cuts, fields, brs, [g_u, g_y, g_T, g_S, g_w, g_tp], F2)
                pq1_tot = dim_pq1 - dim_A
                assert pq1_tot == p1_r["pq_tot"], (tag, idx, pq1_tot, p1_r["pq_tot"])
                pq1_pt = pq1_tot // F2.deg

                if extra_by_name:
                    dim_pq2, _ = image_rank(cuts, fields, brs, [g_u, g_y, g_T, g_S, g_w, g_tp] + list(extra_by_name.values()), F2)
                    pq2_tot = dim_pq2 - dim_A
                    assert pq2_tot % F2.deg == 0
                    pq2_pt = pq2_tot // F2.deg
                else:
                    pq2_tot, pq2_pt = pq1_tot, pq1_pt

            new_over_p1 = pq2_tot - pq1_tot
            open_after = delta_tot - pq2_tot
            place_delta += delta_tot
            place_base += base_tot
            place_pq1 += pq1_tot
            place_pq2 += pq2_tot
            grand_new_over_p1 += new_over_p1

            rs = by_rule_tot.setdefault(rule, {"centres": 0, "open_before": 0, "new_over_push1": 0, "open_after": 0})
            rs["centres"] += 1
            rs["open_before"] += (delta_tot - pq1_tot)
            rs["new_over_push1"] += new_over_p1
            rs["open_after"] += open_after

            # Pick one representative per finite rule PQ-1..PQ-10 (d_res=1) for Weierstrass cross-check!
            if rule in {f"PQ-{i}" for i in range(1, 11)} and c["d_res"] == 1 and rule not in w_targets:
                w_targets[rule] = (idx, pm, delta_pt, pq1_pt, pq2_pt)

            print(
                f"  #{idx:2d} [{rule:18s}] {c['kind']:4s} geo={F2.deg:2d} mu={c['mu']:2d} n={n:3d} "
                f"d={delta_pt:3d} | base={base_pt:3d} pq1={pq1_pt:3d} -> pq2={pq2_pt:3d} "
                f"(+{new_over_p1:2d}, open={open_after:2d})",
                flush=True,
            )
            recs.append({
                "idx": idx, "rule": rule, "pole_mode": pm, "kind": c["kind"],
                "d_res": c["d_res"], "geo": F2.deg, "mu": c["mu"], "n_used": n,
                "beta": str(c["beta"]) if not binf else "inf",
                "cubic_configs": sorted(cub_set),
                "n_branches": len(brs), "max_H": max(H_list),
                "nakayama_layer_passed": True,
                "delta_pt": delta_pt, "delta_tot": delta_tot,
                "base_pt": base_pt, "base_tot": base_tot,
                "pq1_pt": pq1_pt, "pq1_tot": pq1_tot,
                "pq2_pt": pq2_pt, "pq2_tot": pq2_tot,
                "new_over_push1": new_over_p1,
                "open_after": open_after,
                "push2_generators": list(extra_by_name.keys()),
                "push2_branch_orders": extra_orders,
            })

        # Independent Weierstrass engine cross-checks on ALL 10 finite rules PQ-1..PQ-10!
        print(f"  Running 10 independent Weierstrass cross-checks (PQ-1..PQ-10) on {tag}...", flush=True)
        F_w, data_w, cs_w = enumerate_centres(h, WID)
        w_checks = []
        for rule in [f"PQ-{i}" for i in range(1, 11)]:
            idx, pm, d_pt, pq1_exp, pq2_exp = w_targets[rule]
            c_w = cs_w[idx]
            kp = 2 * d_pt + 4
            cp = max(10 * d_pt + 4 * c_w["mu"] + 240, 340)
            for _ in range(3):
                try:
                    C_w, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F_w, data_w, c_w, cp)
                    te, se, _ = base_elements(C_w, Eb_sh, Nt_sh, Ns_sh, d0, kp)
                    g_pq1, g_pq2 = weierstrass_pq2_gens(C_w, c_w, is_P, te, se, kp, rule, pm)
                    rk1 = span_gain_lazy(C_w, g_pq1, d_pt, kp)
                    rk2 = span_gain_lazy(C_w, g_pq2, d_pt, kp)
                    break
                except PrecisionExhausted:
                    cp *= 2
            assert rk1 == pq1_exp and rk2 == pq2_exp, (tag, rule, idx, rk1, pq1_exp, rk2, pq2_exp)
            print(f"    Weierstrass match [{rule:5s}] #{idx:2d} (d={d_pt:2d}): pq1={rk1}, pq2={rk2}/{d_pt} OK", flush=True)
            w_checks.append({"rule": rule, "idx": idx, "delta_pt": d_pt, "pq1_weierstrass": rk1, "pq2_weierstrass": rk2})

        print(f"  >>> {tag} SUBTOTAL: delta={place_delta}, pq1={place_pq1}, pq2={place_pq2}, new_over_Push1=+{place_pq2 - place_pq1}, open={place_delta - place_pq2}", flush=True)
        grand_delta += place_delta
        grand_base += place_base
        grand_pq1 += place_pq1
        grand_pq2 += place_pq2
        out_places.append({
            "place": tag, "h": h, "centres": recs,
            "weierstrass_crosschecks": w_checks,
            "delta_tot": place_delta, "base_tot": place_base,
            "pq1_tot": place_pq1, "pq2_tot": place_pq2,
            "new_over_push1": place_pq2 - place_pq1,
            "open_after": place_delta - place_pq2,
        })

    assert grand_delta == 4856 and grand_base == 3192 and grand_pq1 == 4232
    assert grand_pq2 - grand_pq1 == grand_new_over_p1
    cert = {
        "task": "Paper 4 Exact Genus Push-2 — all 58 PQ=0 centres (13 new all-valuation lemmas + 20 Weierstrass cross-checks)",
        "prime": P,
        "f22_negative_selftest_passed": True,
        "grand_delta_PQ": grand_delta,
        "grand_base_T5_PQ": grand_base,
        "grand_pq1_push1": grand_pq1,
        "grand_pq2_push2": grand_pq2,
        "new_over_push1_total": grand_new_over_p1,
        "grand_pq_open_after_push2": grand_delta - grand_pq2,
        "by_rule": by_rule_tot,
        "weierstrass_crosschecks_total": sum(len(p["weierstrass_crosschecks"]) for p in out_places),
        "elapsed_sec": round(time.time() - t0, 2),
        "places": out_places,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({cert['elapsed_sec']}s): PQ=0 Push-2 = {grand_pq2}/{grand_delta} (+{grand_new_over_p1} over Push-1, open={grand_delta - grand_pq2}). Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
