"""Triple pole clusters at the mu = 8 centres above R = inf (b0 = -625/14) and R = 0 (b0 = -1/14).

Arithmetic argument (valuation v centred at the centre, e = v(u) > 0, u = 1/R resp. R):
 (1) t is integral (Lemma T at R = inf / R = 0, certified in p4_lemmas.certify_regimes).
 (2) On every branch through the centre t-bar takes the single value t0 (asserted below), so
     the residue of t under v is t0, the reduced phase Phi'_0 has c1 = c2 = c3 = 0 at z = inf
     (resp. d_-1 = d0 = d1 = 0 at z = 0) and c4 = -16600 (resp. d2 = 8/3125) is a unit:
     three zeros {R, z1, z2} of Phi' form a triple pole cluster at the pole z = inf (resp. 0)
     with amplitude log-residue gamma = -1/2, while the other two zeros r1, r2 of F_* reduce
     to two distinct regular simple zeros with DIFFERENT (L1) residues (asserted).
 (3) r1, r2 have integral, different jets, so they cannot be paired together; hence each is
     paired with a cluster root, so h(z1), h(z2) are integral, and Lemma 3.3(b) gives
     v(w1) = v(w2) = e for the cluster coordinates w = 1/z (resp. z).
 (4) Consequences (all valuations >= 0, using v(r_i) = 0):
     R = inf:  v(s^4 zeta) = 2e;  g1 = s^2 zeta (unit), 1/g1, s^3 f3, s^3 tau_sigma, s*vartheta.
     R = 0  :  v(f0) = 2e;        g1 = f0/R^2 (unit), 1/g1, f1/R,  tau_sigma/R,  R*vartheta.
"""
import sys, json
sys.dont_write_bytecode = True
import sympy as sp
from flint import fq_default_poly_ctx
from p4_common import P, N_B
from p4_places import *
from p4_lemmas import fstar_symbolic, jet_residue, z as Z_, R as R_, b as B_, t as T_, s as S_
from p4_inspect import reduced_quintic, classify, branch_values
from p4_puiseux import extend

_F, FS, _phi, _alpha = fstar_symbolic()


def coeff_triplets(scaled):
    """f_i = A_i(u) + B_i(u) b + C_i(u) t  with u = s (R = inf, s^4-scaled) or u = R (R = 0)."""
    out = []
    for fi in FS:
        ex = sp.expand(sp.cancel(S_**4 * fi.subs(R_, 1/S_))) if scaled else sp.expand(fi.subs(R_, S_))
        A = sp.Poly(ex.coeff(B_, 0).coeff(T_, 0), S_)
        Bp = sp.Poly(ex.coeff(B_, 1), S_)
        Cp = sp.Poly(ex.coeff(T_, 1), S_)
        out.append([[int(c) % P for c in reversed(p.all_coeffs())] for p in (A, Bp, Cp)])
    return out


def el_of_f(C, trip, b0, t_el):
    K, RX = C.K, C.RX
    A, Bp, Cp = (RX([K(c) for c in L]) for L in trip)
    b_el = C.add(C.const(b0), C.y_el())
    e = C.add(C.series(A), C.mul(C.series(Bp), b_el))
    return C.add(e, C.mul(C.series(Cp), t_el))


def run_centre(name, h, b0_int, r0_val):
    m = 138
    prec = min(WID, m + 260)
    F, data, cs = enumerate_centres(h, prec)
    K = F.K
    cands = [c for c in cs if c["kind"] == "fin" and c["d_res"] == 1 and c["beta"] == K(b0_int)]
    assert len(cands) == 1, "triple-pole centre not found"
    c = cands[0]
    assert c["mu"] == 8
    tr = lambda r: F.RX(r.coeffs()[:prec])
    rows = taylor_y([tr(r) for r in data[0]], c["beta"])
    d0c, br, D = centre_delta(F, rows, c["mu"], prec)
    cp = min(prec, 6 * d0c + 4 * c["mu"] + 60)
    C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
    kp = 2 * d0c + 2
    t_el, s_el, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
    rec = {"centre": name, "b0": b0_int, "mu": c["mu"], "delta": d0c, "branches": sorted([list(x) for x in br], reverse=True)}
    # (2) branch values of t-bar
    bv = branch_values(E_sh, F, c["mu"], Nt_sh, [Eb_sh, [d0]])
    tvals = sorted(set(int(str(v[2])) if v[3] is not None and v[3] >= 0 else -1 for v in bv))
    b0 = K(b0_int)
    t0 = (K(6) * b0 + K(25 if h is None else 1)) / K(12)
    assert tvals == [int(str(t0))], f"t-bar branch values {tvals} != t0"
    rec["t_branch_values"] = tvals
    # reduced quintic and the two regular roots
    RXK = fq_default_poly_ctx(K)
    q = reduced_quintic(K, None if h is None else K(0), b0, t0)
    rec["reduced_quintic_roots"] = classify(K, RXK, q, None if h is None else K(0))
    Fq = RXK(q)
    if h is None:
        assert Fq.degree() == 2
        quad = Fq
    else:
        quad, rr = divmod(Fq, RXK([K(0), K(0), K(0), K(1)]))
        assert rr.is_zero() and quad.degree() == 2 and not quad[0].is_zero()
    assert not (quad.derivative().gcd(quad)).degree() > 0
    PQ = RXK([K(625), K(0), K(14), K(0), K(1)])
    assert quad.gcd(PQ).degree() == 0 and not quad(K(25)).is_zero() and not quad[0].is_zero()
    # jets at r1, r2 (phi_0 = F/(Omega) up to a constant; constants do not affect equality)
    fac = quad.factor()[1]
    if len(fac) == 2:
        roots = [(-f_[0] / f_[1], K) for f_, _ in fac]
        KK = K
        emb = lambda x: x
    else:
        F2, embk, emb_p, r1 = extend(F, fac[0][0])
        KK = F2.K
        emb = embk
        qq = emb_p(quad)
        roots = [(rt, KK) for rt, _ in qq.roots()]
    Om = [K(0), K(15625), K(-625), K(350), K(-25), K(14), K(-1)]   # z P Q (25 - z) expanded below
    Om = None
    zP = [K(25), K(6), K(1)]; zQ = [K(25), K(-6), K(1)]
    from p4_lemmas import polymul
    Omc = polymul(polymul(polymul([K(0), K(1)], zP, K), zQ, K), [K(25), K(-1)], K)
    Nq = [emb(x) for x in q]
    Dq = [emb(x) for x in Omc]
    jets = [jet_residue(Nq, Dq, rt, KK) for rt, _ in roots]
    assert len(jets) == 2 and jets[0] != jets[1], "regular jets coincide"
    rec["regular_root_jets_distinct"] = True
    # (4) generators
    trip = coeff_triplets(h is None)
    fe = [el_of_f(C, tp, b0, t_el) for tp in trip]          # f0..f3, zeta (scaled at R = inf)
    u = C.u_pow(1)
    if h is None:
        g1 = C.div(fe[4], C.u_pow(2), kp)                   # s^2 zeta
        g2 = C.div(fe[3], u, kp)                            # s^3 f3
        g3 = C.div(s_el, u, kp)                             # s^3 tau
        names = ["t", "s^4 tau", "s^2 zeta", "1/(s^2 zeta)", "s^3 f3", "s^3 tau", "s*vartheta"]
    else:
        g1 = C.div(fe[0], C.u_pow(2), kp)                   # f0 / R^2
        g2 = C.div(fe[1], u, kp)                            # f1 / R
        g3 = C.div(s_el, u, kp)                             # tau / R
        names = ["t", "tau", "f0/R^2", "R^2/f0", "f1/R", "tau/R", "R*vartheta"]
    from p4_inspect import branch_orders
    o1 = branch_orders(C, g1, E_sh, c["mu"], 4 * kp)
    assert all(o == 0 for o in o1), f"g1 not a unit on every branch: {o1}"
    g1inv = C.div(C.const(K(1)), g1, kp)
    tau = s_el
    num = C.add(C.sub(C.mul(tau, tau), C.mul(fe[2], tau)), C.mul(fe[3], fe[1]))
    dn = C.mul(fe[4], fe[0])
    th = C.mul(C.div(num, dn, kp + 8), u)                   # u * vartheta
    gens = [t_el, s_el, g1, g1inv, g2, g3, th]
    rec["branch_orders"] = {}
    for nm, g in zip(names, gens):
        assert g[0] <= kp
        bo = branch_orders(C, g, E_sh, c["mu"], 4 * kp)
        assert all(o is None or o >= 0 for o in bo), f"{nm} has a pole on a special branch: {bo}"
        rec["branch_orders"][nm] = bo
    gains = {}
    gains["base [t, tau]"] = span_gain(C, gens[:2], d0c, kp)
    gains["base + Lemma3.3(b) generators"] = span_gain(C, gens, d0c, kp)
    rec["pole_orders"] = {nm: g[0] for nm, g in zip(names, gens)}
    rec["gains_per_point"] = gains
    return rec


if __name__ == "__main__":
    out = [run_centre("R=inf", None, 785672, None), run_centre("R=0", [0, 1], 642859, 0)]
    print(json.dumps(out, indent=1))
    json.dump(out, open("triple_centres.json", "w"), indent=1, sort_keys=True)
