"""T5 Target 2: symbolic / F_p certificates for the cluster lemmas C3 (config R^3 reg^2) and
C4 (config R^4 reg^1).  Output: certs/T2_cluster_lemmas_cert.json.

Common facts (regular cluster of m stationary roots y_i, Phi' = prod_j (z - y_j) B(z), B unit):
 (M)  with x_j = y_i - y_j (j != i) and e_k the elementary symmetric functions of the x_j,
      24 B^3 e_{m-1}^3 h(y_i) = B^2 q_m(x) + Theta,   q_m = 18 e_{m-3} e_{m-1} - 20 e_{m-2}^2,
      Theta has integral coefficients (polynomials in the Taylor coefficients of B, A'/A),
      every monomial of total degree >= deg q_m + 1 and of degree <= 2 in each x_j.
      (m = 2: (L2); m = 3: the RA identity q_3 = -20x^2-22xy-20y^2.)
 Consequence (exponents <= 2): if the x_j have valuations d1 <= d2 <= ... and the initial form of
 q_m does not vanish, then v(h(y_i)) = v(init q_m) - 3 sum d_j exactly; for m = 4:
      v(h) = -(d1 + d2 + 3 d3), and the initial form can vanish only if d2 = d3.

LEMMA C3 (R^3 reg^2 on every branch).  Roots: R, xi1, xi2 near r0 (regular triple cluster),
 eta1, eta2 near a regular c != r0 (L2 pair).  Then with a = xi1-R, b = xi2-R:
   v(a) = v(b) =: e', v(a+b) = e', and either (tight) v(a-b) = C > e', 3 v(eta1-eta2) = e' + 3C,
   or (equal depth) v(a-b) = e', 3 v(eta1-eta2) = 4e'.
 Hence g1^2/(g0 g2)@R, g0/g1@R, (g0/g1) vartheta_R, Y = F_fer'(tau)/(zeta g0), Z = Y^3 g1/g0 are integral.
LEMMA C4 (R^4 reg^1 on every branch).  Roots: R, y1, y2, y3 near r0 (regular 4-cluster), r regular
 simple.  Then v(y1-R) = v(y2-R) = v(y3-R) =: e', v(e1(a)) = e', v(e2(a)) = 2e' (a_i = y_i - R);
 hence g1^2/(g0 g2)@R, g0/g1@R, (g0/g1) vartheta_R are integral.
(Proofs: T5_REPORT.md, section 3; the computational facts are asserted below.)
"""
import sys, json, hashlib, itertools
from pathlib import Path
sys.dont_write_bytecode = True
import sympy as sp

P = 1000003
OUT = str(Path(__file__).resolve().parent / "certs" / "T2_cluster_lemmas_cert.json")


def cluster_identity(m):
    """Verify (M) for a regular m-cluster at y_i = 0 (w = z - y_i)."""
    w = sp.Symbol("w")
    xs = sp.symbols(f"x1:{m}")
    Bs = sp.symbols("B0:5")
    a0, a1 = sp.symbols("a0 a1")
    Bz = sum(Bs[k] * w**k / sp.factorial(k) for k in range(5))
    phi = w * sp.prod([w + x for x in xs]) * Bz
    d = [sp.expand(sp.diff(phi, w, k).subs(w, 0)) for k in (1, 2, 3)]
    Ph2, Ph3, Ph4 = d
    App = a1 + a0**2
    lhs = sp.expand(-12 * App * Ph2**2 + 12 * a0 * Ph3 * Ph2 + 3 * Ph4 * Ph2 - 5 * Ph3**2)  # = 24 Phi2^3 h
    e = [sp.Integer(1)] + [sp.expand(sum(sp.prod(c) for c in itertools.combinations(xs, k))) for k in range(1, m)]
    em = lambda k: e[k] if 0 <= k <= m - 1 else 0
    assert sp.expand(Ph2 - Bs[0] * em(m - 1)) == 0
    qm = sp.expand(18 * em(m - 3) * em(m - 1) - 20 * em(m - 2)**2)
    Theta = sp.expand(lhs - Bs[0]**2 * qm)
    pT = sp.Poly(Theta, *xs)
    mind = min(sum(mm) for mm in pT.monoms())
    maxexp = max(max(mm) for mm in pT.monoms())
    pq = sp.Poly(qm, *xs)
    assert mind >= pq.total_degree() + 1 and maxexp <= 2 and max(max(mm) for mm in pq.monoms()) <= 2
    return {"m": m, "q_m": str(sp.factor(qm)), "Theta_min_degree": mind, "max_exponent": maxexp}


def lemma_C3():
    s = sp.Symbol("s")
    q2 = lambda X, Y: -20 * X**2 - 22 * X * Y - 20 * Y**2
    # equal depth: h(xi1) + h(xi2) must cancel at leading order:
    # q2(s, s-1)/(s(s-1))^3 + q2(1, 1-s)/(1-s)^3 = 0  <=>  q2(s,s-1) - s^3 q2(1,1-s) = 0
    expr = sp.expand(q2(s, s - 1) - s**3 * q2(1, 1 - s))
    fac = sp.factor(expr)
    quart = sp.Poly(10 * s**4 - 21 * s**3 + 10 * s**2 - 21 * s + 10, s)
    assert sp.expand(expr - 2 * (s - 1) * quart.as_expr()) == 0
    v_m1 = int(quart.eval(-1))
    assert v_m1 % P != 0                                   # sigma = -1 excluded: v(a + b) = e'
    r_q2 = int(sp.resultant(10 * s**2 + 11 * s + 10, 10 * (1 - s)**2 + 11 * (1 - s) + 10, s))
    assert r_q2 % P != 0
    return {"equal_depth_condition": str(fac), "quartic_at_sigma=-1": v_m1, "RA_resultant": r_q2,
            "tight_case_orders": "h(xi_i) = -+5/(6 B a (a-b)^3)(1+o(1)): orders -e'-3C, opposite signs",
            "unequal_depth": "orders -4A vs -A-3D differ: excluded"}


def lemma_C4():
    s = sp.Symbol("s")
    X = sp.Symbol("X")
    e = lambda xs: [sum(xs), sum(a * b for a, b in itertools.combinations(xs, 2)), sp.prod(xs)]
    def q4(xs):
        e1, e2, e3 = e(xs)
        return sp.expand(18 * e1 * e3 - 20 * e2**2)
    out = {}
    assert sp.expand(q4([X, X, X]) + 126 * X**4) == 0
    out["q4(X,X,X)"] = "-126 X^4"
    A, B_ = sp.symbols("A B")
    assert sp.expand(q4([A, B_, B_]) - B_**2 * (-62 * A**2 - 44 * A * B_ - 20 * B_**2)) == 0
    out["q4(A,B,B)"] = "B^2 (-62 A^2 - 44 A B - 20 B^2)"
    # (b-2): y2, y3 a deeper pair seen from y1, ratio s = X0/X2 root of 31 s^2 + 22 s + 10;
    # e1(a) ~ X2 (3s - 2), e2(a) ~ X2^2 (s - 1)(3s - 1)
    g = sp.Poly(31 * s**2 + 22 * s + 10, s)
    res = {f: int(sp.resultant(g.as_expr(), f, s)) for f in (3 * s - 2, s - 1, 3 * s - 1)}
    assert all(v % P for v in res.values())
    out["b2_resultants"] = {str(k): v for k, v in res.items()}
    # (b-4): all four points distinct at equal depth.  Positions (scaled, relative to y1 = 0):
    # R -> 1, y2 -> p2, y3 -> p3.
    p2, p3, T = sp.symbols("p2 p3 T")
    pos = {0: sp.Integer(1), 1: sp.Integer(0), 2: p2, 3: p3}
    def xs_at(i):
        return [pos[i] - pos[j] for j in range(4) if j != i]
    q1 = q4(xs_at(1))
    E3 = {i: sp.expand(sp.prod(xs_at(i))) for i in (2, 3)}
    Q = {i: q4(xs_at(i)) for i in (2, 3)}
    Delta = sp.expand(Q[2] * E3[3]**3 - Q[3] * E3[2]**3)
    dist = sp.expand(p2 * p3 * (p2 - 1) * (p3 - 1) * (p2 - p3))
    a = [pos[i] - pos[0] for i in (1, 2, 3)]
    e1a, e2a, _ = e(a)
    certs = {}
    for name, extra in (("e1(a)", sp.expand(e1a)), ("e2(a)", sp.expand(e2a))):
        G = sp.groebner([q1, Delta, sp.expand(T * dist - 1), extra], p2, p3, T, modulus=P, order="grevlex")
        assert list(G.exprs) == [1], f"{name} can vanish on an admissible equal-depth configuration"
        certs[name] = "1 in (q4^(1), Delta_23, T*dist - 1, " + name + ")  over GF(p)"
    # the same with the extra possibility that both inits at y2, y3 vanish is contained in Delta = 0.
    out["b4_groebner"] = certs
    # finite solution set sanity: number of admissible (b-4) configurations (dimension 0 check)
    G0 = sp.groebner([q1, Delta, sp.expand(T * dist - 1)], p2, p3, T, modulus=P, order="lex")
    out["b4_lex_basis_last_degree"] = sp.Poly(G0.exprs[-1], T).degree() if G0.exprs != [1] else 0
    out["b4_admissible_nonempty"] = G0.exprs != [1]
    return out


def main():
    cert = {"prime": P}
    cert["identity_m3"] = cluster_identity(3)
    cert["identity_m4"] = cluster_identity(4)
    cert["lemma_C3"] = lemma_C3()
    cert["lemma_C4"] = lemma_C4()
    cert["script_sha256"] = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    json.dump(cert, open(OUT, "w"), indent=1, sort_keys=True)
    print(json.dumps(cert, indent=1))


if __name__ == "__main__":
    main()
