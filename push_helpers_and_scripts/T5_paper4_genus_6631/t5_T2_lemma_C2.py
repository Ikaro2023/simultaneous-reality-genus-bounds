"""T5 Target 2: symbolic / F_p certificate for cluster Lemma C2 (configuration R^2 reg^3).
Output: certs/T2_lemma_C2_cert.json.

Setting (same conventions as t5_T2_cluster_lemmas.py, identity (M)).  On every centred valuation v
the reduced configuration is R^2 reg^3: the singleton R and ONE F_* root xi reduce to the regular
point r0 (a regular 2-cluster), the three other F_* roots eta_1, eta_2, eta_3 reduce to a regular
point c != r0 (a regular 3-cluster); zeta = f_4 is a unit.  Write d = v(xi - R) > 0.

(M), m = 2:  24 B^3 x^3 h(xi) = B^2 (-20) + Theta_2,  x = xi - R, Theta_2 of degree >= 1 in x
             => v(h(xi)) = -3 d exactly.
(M), m = 3:  24 B^3 e_2^3 h(eta_a) = B^2 q_3(x) + Theta_3,  q_3 = -2 (10 x1^2 + 11 x1 x2 + 10 x2^2),
             x = (eta_a - eta_b, eta_a - eta_c),  Theta_3 of total degree >= 3, exponents <= 2.

LEMMA C2.  All three differences eta_a - eta_b have the same valuation D > 0 and 3 d = 4 D.
Consequently  Y = F_fer'(tau)/(zeta g0@R)  (v = v(zeta) + 2D - d >= 2D/3)  and  Z = Y^3 g1/g0@R
(v >= 2D - 4D/3 = 2D/3) and w = g0/g1@R (v = d) are integral at every such valuation, and so are
A1 = F'^2 g1/(zeta^2 g0^3) (v = 0), A2 = tb zeta g0/F' (v >= D/3), A3 = tb^2/g0 (>= 2D/3),
A4 = tb^3/g0^2 (>= D/3), A5 = Pr/g0 (= 2D/3), A6 = Pr/F' (= 0), using v(F') = v(Pr) = 2D exactly
(F' = zeta^2 (xi-eta_j)(xi-eta_k)(eta_i-eta_j)(eta_i-eta_k), Pr = zeta^4 (xi-eta_i)^2 (eta_j-eta_k)^2),
v(tb) >= D (tb = zeta[(xi-eta_j)(eta_i-eta_k) + (xi-eta_k)(eta_i-eta_j)]), v(g1/g0) = -d.

Proof.  The D4 pairing (G3) pairs xi with some eta_i; the complementary pair {eta_j, eta_k} must
satisfy h(eta_j) = h(eta_k).
 (U1) unequal depth, deep pair {eta_j, eta_k} (D2 > D1): h(eta_j) = -5/(6 B x1 x2^3)(1 + o(1)),
      h(eta_k) = +5/(6 B x1 x2^3)(1 + o(1)) (x2 -> -x2): opposite leading terms, char != 2,3,5.
 (U2) unequal depth, deep pair {eta_i, eta_j}: v(h(eta_k)) = -4 D1 (q_3(X,X) = -62 X^2 is a unit
      multiple), v(h(eta_j)) = -D1 - 3 D2 < -4 D1.  Excluded.
 (E)  equal depth D.  Scale eta_i -> 0, eta_j -> 1, eta_k -> sigma (sigma != 0, 1 residues).
      If the initial forms q_3(1, 1-sigma), q_3(sigma, sigma-1) both vanish: excluded by a
      nonzero resultant.  If exactly one vanishes the two orders differ.  Otherwise the leading
      coefficients must agree:  sigma^3 q(1,1-sigma) + q(sigma,sigma-1) = 0, which factors as
      (sigma + 1)(10 s^4 - 41 s^3 + 72 s^2 - 41 s + 10)  (q = 10X^2+11XY+10Y^2).
      On these roots q(1, sigma) != 0 (resultant / value 9 at sigma = -1), so
      v(h(eta_i)) = 2D - 6D = -4D exactly, and h(xi) = h(eta_i) gives 3d = 4D.          QED
(The (M) identities for m = 2, 3 are re-verified below; m = 3 and the exponent bound are those of
T2_cluster_lemmas_cert.json.)
"""
import sys, json, hashlib, itertools
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import sympy as sp
from t5_T2_cluster_lemmas import cluster_identity

P = 1000003
OUT = str(Path(__file__).resolve().parent / "certs" / "T2_lemma_C2_cert.json")


def mod_nonzero(n):
    n = sp.Integer(n)
    return int(n) % P != 0


def lemma_C2():
    s, X, Y_ = sp.symbols("s X Y")
    q = lambda a, b_: 10 * a**2 + 11 * a * b_ + 10 * b_**2          # q_3 = -2 q
    out = {}
    # (U2): q_3(X, X) = -62 X^2
    assert sp.expand(-2 * q(X, X) + 62 * X**2) == 0
    out["q3(X,X)"] = "-62 X^2"
    # (U1): leading terms of h at the deep pair have opposite signs (init form -20 x1^2 / (x1^3 x2^3))
    x1, x2 = sp.symbols("x1 x2")
    lead_j = -20 * x1**2 / (x1**3 * x2**3)
    lead_k = -20 * x1**2 / (x1**3 * (-x2)**3)
    assert sp.simplify(lead_j + lead_k) == 0
    out["U1_leading_sum"] = "0  (h(eta_j) + h(eta_k) = o(h(eta_j)), so h(eta_j) - h(eta_k) != 0 since p != 2)"
    # (E): equal-depth condition
    expr = sp.expand(s**3 * q(1, 1 - s) + q(s, s - 1))
    quart = 10 * s**4 - 41 * s**3 + 72 * s**2 - 41 * s + 10
    assert sp.expand(expr - (s + 1) * quart) == 0
    out["equal_depth_condition"] = str(sp.factor(expr))
    # both initial forms vanishing simultaneously
    r_both = int(sp.resultant(q(1, 1 - s), q(s, s - 1), s))
    assert mod_nonzero(r_both)
    out["Res(q(1,1-s), q(s,s-1))"] = r_both
    # sigma != 0, 1 on the admissible set
    assert mod_nonzero(quart.subs(s, 0)) and mod_nonzero(quart.subs(s, 1))
    out["quartic(0), quartic(1)"] = [int(quart.subs(s, 0)), int(quart.subs(s, 1))]
    # initial form at eta_i (x = (-1, -sigma)) is nonzero on the admissible set
    v_m1 = int(q(1, -1))
    assert mod_nonzero(v_m1)
    r_i = int(sp.resultant(q(1, s), quart, s))
    assert mod_nonzero(r_i)
    out["q(1,-1)"] = v_m1
    out["Res(q(1,s), quartic)"] = r_i
    # also the leading coefficients of the equal-depth jets at eta_j, eta_k are nonzero there
    # (needed so that 'exactly one vanishes' is the only other case): covered by r_both together
    # with the factorisation; record the resultants of each init form with the condition.
    out["Res(q(1,1-s), (s+1) quartic)"] = int(sp.resultant(q(1, 1 - s), expr, s))
    out["Res(q(s,s-1), (s+1) quartic)"] = int(sp.resultant(q(s, s - 1), expr, s))
    # valuation bookkeeping (symbolic in D): 3 d = 4 D
    D = sp.Symbol("D", positive=True)
    d = sp.Rational(4, 3) * D
    vY = 2 * D - d
    vZ = 3 * vY - d
    # v(Ffer') = v(Pr) = 2D exactly, v(tb) >= D, v(g0) = d, v(g1/g0) = -d, v(zeta) = 0
    vF, vPr, vtb = 2 * D, 2 * D, D
    extra = {"A1 = Ffer'^2 g1/(zeta^2 g0^3)": 2 * vF - 2 * d - d,
             "A2 = tb zeta g0/Ffer' (lower bound)": vtb + d - vF,
             "A3 = tb^2/g0 (lower bound)": 2 * vtb - d,
             "A4 = tb^3/g0^2 (lower bound)": 3 * vtb - 2 * d,
             "A5 = Pr/g0": vPr - d,
             "A6 = Pr/Ffer'": vPr - vF}
    assert vY > 0 and vZ > 0 and all(x >= 0 for x in extra.values())
    out["valuations"] = {"d": "4D/3", "v(Y) >= 2D - d": str(vY), "v(Z) >= 3 v(Y) - d": str(vZ), "v(w) = d": str(d)}
    out["valuations"].update({k: str(v) for k, v in extra.items()})
    return out


def verify_identity_m2():
    """(M) for m = 2: 24 B^3 x^3 h = -20 B^2 + Theta_2 (Theta_2 of degree >= 1 in x)."""
    w = sp.Symbol("w")
    x = sp.Symbol("x1")
    Bs = sp.symbols("B0:5")
    a0, a1 = sp.symbols("a0 a1")
    Bz = sum(Bs[k] * w**k / sp.factorial(k) for k in range(5))
    phi = w * (w + x) * Bz
    Ph2, Ph3, Ph4 = [sp.expand(sp.diff(phi, w, k).subs(w, 0)) for k in (1, 2, 3)]
    App = a1 + a0**2
    lhs = sp.expand(-12 * App * Ph2**2 + 12 * a0 * Ph3 * Ph2 + 3 * Ph4 * Ph2 - 5 * Ph3**2)
    assert sp.expand(Ph2 - Bs[0] * x) == 0
    Theta = sp.expand(lhs + 20 * Bs[0]**2)
    assert sp.expand(Theta.subs(x, 0)) == 0
    return {"m": 2, "q_m": "-20", "Theta_min_degree": min(sp.Poly(Theta, x).monoms())[0]}


def main():
    cert = {"prime": P, "lemma": "C2 (R^2 reg^3): equal-depth regular triple, 3 v(xi - R) = 4 D",
            "identity_m2": verify_identity_m2(), "identity_m3": cluster_identity(3),
            "lemma_C2": lemma_C2(),
            "generators": ["g0/g1@R", "Y=Ffer'/(zeta g0)", "Z=Y^3 g1/g0", "A1=Ffer'^2 g1/(zeta^2 g0^3)",
                           "A2=tb zeta g0/Ffer'", "A3=tb^2/g0", "A4=tb^3/g0^2", "A5=Pr/g0", "A6=Pr/Ffer'"]}
    cert["script_sha256"] = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    json.dump(cert, open(OUT, "w"), indent=1, sort_keys=True)
    print(json.dumps(cert, indent=1))


if __name__ == "__main__":
    main()
