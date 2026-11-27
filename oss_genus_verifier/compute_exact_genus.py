#!/usr/bin/env python3
"""
compute_exact_genus.py  --  exact geometric genus of a reduced plane curve over Q
==================================================================================

Two *independent* exact routes to the geometric genus g of an (absolutely) irreducible
plane curve  C : f(x,y) = 0  of degree d  (all arithmetic in Q = fractions.Fraction /
sympy exact rational polynomials; no floating point anywhere):

 ROUTE A  (local-conductor route, "all points of P^2 including infinity")
     g_A = (d-1)(d-2)/2 - sum_{P in Sing(C) subset P^2(Qbar)} delta_P
     delta_P = dim_k( O~_P / O_P )  is computed by Max Noether's formula
         delta_P = sum over infinitely-near points Q of P of  m_Q (m_Q - 1)/2
     by an explicit exact blow-up recursion (tangent cone factored over Q, strict transform
     in the chart of each multiple tangent direction).  Singular points at infinity are
     handled in the charts Y=1 / X=1 of P^2.

 ROUTE B  (Riemann-Hurwitz route, Newton-Puiseux ramification data)
     Apply a deterministic rational projective change of coordinates so that
        (i)  f' is monic in y up to a constant (projection from a point NOT on C),
        (ii) the line at infinity meets C transversally in d distinct points,
     so the projection  pi : C~ -> P^1,  (x,y) -> x  has degree n = d and NO ramification /
     bad fibre at x = infinity.  Then
         2 g - 2 = -2 n + R ,    R = sum_{places P of C~} (e_P - 1),
     where the ramification indices e_P are read off from an exact Newton-Puiseux
     analysis (Newton polygon + residual polynomials, recursion through multiple residual
     roots) of f'(x0 + x, y) over every x0 in the zero set of disc_y(f').
     The Riemann-Hurwitz genus g_B uses only these ramification indices (never delta
     invariants); local_delta is invoked separately inside route_B solely for the
     projective-invariance and fiber-discriminant cross-checks below.

 CONSISTENCY CHECKS (all exact):
     * Route A is also evaluated in the transformed model: sum of deltas must be invariant
       under the projective change of coordinates.
     * Fibre identity for every branch fibre x0:
           v_{x0}( disc_y f' )  =  sum_{P over x0} (e_P - 1)  +  2 * sum_{Q in Sing, x(Q)=x0} delta_Q .
     * Fibre degree identity: sum_{P over x0} e_P * [k(P):k(x0)] = n
       (checked directly at rational branch fibres x0 in Q, where k(x0) = Q).

 HONEST LIMITS (the code raises `Unsupported` rather than guessing):
     * All singular points of C, and every multiple tangent direction / multiple Newton
       residual root met during the recursion, must have coordinates in Q.  Singular points with
       irrational coordinates or irrational multiple tangent directions are rejected.
     * The curve must be reduced; geometric irreducibility is certified only from a supplied
       smooth rational point (a Q-irreducible curve with a smooth Q-point is absolutely
       irreducible), see `certify_abs_irreducible`.
     * Route B needs the discriminant to factor so that irrational branch fibres are simple
       (v(disc)=1  =>  exactly one place with e=2); irrational multiple branch fibres -> Unsupported.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction
from math import comb, gcd

import sympy as sp

x, y, z, t = sp.symbols("x y z t")
sys.setrecursionlimit(10000)


class Unsupported(Exception):
    """Configuration outside the exact-rational scope of this implementation."""


# --------------------------------------------------------------------------------------
#  Bivariate rational polynomials as dicts {(i, j): Fraction}  ->  coefficient of u^i v^j
# --------------------------------------------------------------------------------------
def to_dict(expr, g1, g2):
    p = sp.Poly(sp.expand(expr), g1, g2, domain="QQ")
    return {(int(i), int(j)): Fraction(int(c.p), int(c.q)) for (i, j), c in p.terms()}


def clean(d):
    return {k: v for k, v in d.items() if v != 0}


def fr_to_sp(c: Fraction):
    return sp.Rational(c.numerator, c.denominator)


def univ(coeffs):
    """coeffs: list of Fractions, coeffs[k] = coefficient of t^k  ->  sympy Poly in t over QQ."""
    return sp.Poly(sum(fr_to_sp(c) * t**k for k, c in enumerate(coeffs)), t, domain="QQ")


def lin_root(q: sp.Poly) -> Fraction:
    """root of a degree-1 sympy Poly in t, as Fraction"""
    a, b = q.all_coeffs()
    r = sp.Rational(-b, a)
    return Fraction(int(r.p), int(r.q))


# --------------------------------------------------------------------------------------
#  ROUTE A : Noether blow-up recursion
# --------------------------------------------------------------------------------------
def local_delta(g: dict, depth: int = 0):
    """delta invariant (and multiplicity sequence) of the plane curve germ g(u,v)=0 at the origin.
    g : dict {(i,j): Fraction}, reduced germ.  Returns (delta, [multiplicities >= 2 of the
    infinitely near points, in depth-first order])."""
    g = clean(g)
    if depth > 400:
        raise Unsupported("blow-up recursion depth exceeded (non-reduced germ?)")
    if not g:
        raise Unsupported("zero polynomial germ")
    m = min(i + j for (i, j) in g)
    if m <= 1:
        return 0, []
    cone = {(i, j): c for (i, j), c in g.items() if i + j == m}
    delta = m * (m - 1) // 2
    seq = [m]
    # H(t) = cone(1,t) = sum_j c_{m-j,j} t^j ; direction [1:t0]
    H = [cone.get((m - j, j), Fraction(0)) for j in range(m + 1)]
    deg_H = max(j for j in range(m + 1) if H[j] != 0)
    # direction [0:1] has multiplicity m - deg_H
    mult_inf = m - deg_H
    Hp = univ(H[: deg_H + 1])
    _, facs = Hp.factor_list()
    # --- finite directions
    for q, mu in facs:
        if mu == 1:
            continue  # strict transform is smooth there (multiplicity <= mu = 1)
        if q.degree() != 1:
            raise Unsupported(
                f"multiple irrational tangent direction (factor {q.as_expr()} ^ {mu}) at depth {depth}"
            )
        t0 = lin_root(q)
        new = {}
        for (i, j), c in g.items():
            # y = x (y1 + t0):  x^i y^j -> x^{i+j} sum_k C(j,k) t0^{j-k} y1^k
            for k in range(j + 1):
                key = (i + j - m, k)
                new[key] = new.get(key, Fraction(0)) + c * comb(j, k) * t0 ** (j - k)
        d_, s_ = local_delta(new, depth + 1)
        delta += d_
        seq += s_
    # --- direction [0:1]  (x = y x1 ; point (x1,y) = (0,0))
    if mult_inf >= 2:
        new = {}
        for (i, j), c in g.items():
            key = (i, i + j - m)
            new[key] = new.get(key, Fraction(0)) + c
        d_, s_ = local_delta(new, depth + 1)
        delta += d_
        seq += s_
    return delta, seq


# --------------------------------------------------------------------------------------
#  Curve objects
# --------------------------------------------------------------------------------------
def homogenize(f_expr, d):
    f = sp.expand(f_expr)
    F = sp.expand(z**d * f.subs({x: x / z, y: y / z}, simultaneous=True))
    return sp.Poly(F, x, y, z, domain="QQ").as_expr()


def total_degree(f_expr):
    return sp.Poly(f_expr, x, y, domain="QQ").total_degree()


def check_reduced(f_expr):
    c, facs = sp.Poly(f_expr, x, y, domain="QQ").factor_list()
    return all(m == 1 for _, m in facs), [(q.as_expr(), m) for q, m in facs]


def affine_singular_points(f_expr):
    """All singular points of f=0 in A^2 as Fractions; raises Unsupported on irrational ones."""
    fx, fy = sp.diff(f_expr, x), sp.diff(f_expr, y)
    G = sp.groebner([f_expr, fx, fy], y, x, order="lex", domain="QQ")
    if list(G.exprs) == [1]:
        return []
    elim = [g for g in G.exprs if g.free_symbols <= {x} and g.free_symbols]
    if not elim:
        raise Unsupported("singular locus not zero-dimensional (non-reduced curve?)")
    e = sp.Poly(elim[0], x, domain="QQ")
    pts = []
    for q, _m in e.factor_list()[1]:
        if q.degree() != 1:
            raise Unsupported(f"singular point with irrational x-coordinate: root of {q.as_expr()}")
        a, b = q.all_coeffs()
        x0 = -sp.Rational(b, a)
        polys = [sp.Poly(sp.expand(h.subs(x, x0)), y, domain="QQ") for h in (f_expr, fx, fy)]
        gg = polys[0]
        for h in polys[1:]:
            gg = sp.gcd(gg, h)
        if gg.degree() < 1:
            raise Unsupported("elimination root without a singular point (internal inconsistency)")
        for q2, _ in gg.factor_list()[1]:
            if q2.degree() != 1:
                raise Unsupported(f"singular point with irrational y-coordinate over x={x0}")
            a2, b2 = q2.all_coeffs()
            pts.append((x0, -sp.Rational(b2, a2)))
    return pts


def infinity_singular_points(F_expr):
    """All singular points on Z=0 : returned as (X, Y) rational pairs normalized as (0, 1) or (1, Y0).
    By Euler's identity in char 0, [1:Y0:0] is singular iff Fx(1,Y0,0) = Fy(1,Y0,0) = Fz(1,Y0,0) = 0,
    i.e., Y0 is a root of the gcd of all nonzero restricted partial derivatives.
    """
    Fx, Fy, Fz = (sp.diff(F_expr, v) for v in (x, y, z))
    pts = []
    # point [0:1:0]
    if all(sp.expand(h.subs({x: 0, y: 1, z: 0})) == 0 for h in (Fx, Fy, Fz)):
        pts.append((sp.Integer(0), sp.Integer(1)))
    # points [1:Y:0]
    polys = [sp.Poly(sp.expand(h.subs({x: 1, z: 0})), y, domain="QQ") for h in (Fx, Fy, Fz)]
    polys = [p for p in polys if not p.is_zero]
    if not polys:
        raise Unsupported("all partial derivatives vanish identically on Z=0 (non-reduced curve?)")
    gg = polys[0]
    for h in polys[1:]:
        gg = sp.gcd(gg, h)
    if gg.degree() >= 1:
        for q2, _ in gg.factor_list()[1]:
            if q2.degree() != 1:
                raise Unsupported("singular point at infinity with irrational coordinates")
            a2, b2 = q2.all_coeffs()
            pts.append((sp.Integer(1), -sp.Rational(b2, a2)))
    return pts


def germ_at(F_expr, chart, p):
    """germ (as dict in (u,v)) of F at a projective point given by chart data."""
    u, v = sp.symbols("u v")
    if chart == "Z":  # [x0:y0:1]
        e = F_expr.subs({x: u + p[0], y: v + p[1], z: 1}, simultaneous=True)
    elif chart == "Y":  # [x0:1:0], local (u,v) = (x - x0, z)
        e = F_expr.subs({x: u + p[0], y: 1, z: v}, simultaneous=True)
    else:  # "X": [1:0:0], local (u,v) = (y, z)
        e = F_expr.subs({x: 1, y: u, z: v}, simultaneous=True)
    return to_dict(e, u, v)


def route_A(f_expr, d=None, include_infinity=True):
    """Sum of local delta invariants over ALL singular points of the projective closure."""
    is_red, _ = check_reduced(f_expr)
    if not is_red:
        raise Unsupported("input polynomial is not reduced")
    if d is None:
        d = total_degree(f_expr)
    F = homogenize(f_expr, d)
    local = []
    for (x0, y0) in affine_singular_points(f_expr):
        dl, seq = local_delta(germ_at(F, "Z", (x0, y0)))
        local.append({"point": f"[{x0}:{y0}:1]", "where": "affine", "delta": dl, "mult_seq": seq})
    if include_infinity:
        for (X0, Y0) in infinity_singular_points(F):
            if X0 == 0:
                dl, seq = local_delta(germ_at(F, "Y", (sp.Integer(0),)))
                local.append({"point": "[0:1:0]", "where": "infinity", "delta": dl, "mult_seq": seq})
            else:
                dl, seq = local_delta(germ_infty_Y(F, Y0))
                local.append({"point": f"[1:{Y0}:0]", "where": "infinity", "delta": dl, "mult_seq": seq})
    total = sum(r["delta"] for r in local)
    pa = (d - 1) * (d - 2) // 2
    return {"degree": d, "p_a": pa, "local": local, "sum_delta": total, "genus_A": pa - total}


def germ_infty_Y(F, Y0):
    """germ at [1:Y0:0]: use chart X=1 with local coordinates (y - Y0, z)."""
    u, v = sp.symbols("u v")
    e = F.subs({x: 1, y: u + Y0, z: v}, simultaneous=True)
    return to_dict(e, u, v)


# --------------------------------------------------------------------------------------
#  ROUTE B : Newton-Puiseux ramification + Riemann-Hurwitz
# --------------------------------------------------------------------------------------
def lower_hull_edges(g: dict):
    """Edges of the Newton polygon from (0,m) to (i0,0): list of ((ia,ja),(ib,jb))."""
    pts = sorted(set(g.keys()))
    m = min(j for (i, j) in pts if i == 0)
    i0 = min(i for (i, j) in pts if j == 0)
    P = [(i, j) for (i, j) in pts if i <= i0 and not (i == 0 and j != m)]
    hull = []
    for p in P:  # monotone chain, lower hull, sorted by i then j
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            cross = (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1)
            if cross <= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    # keep the portion ending at (i0,0)
    end = hull.index((i0, 0))
    hull = hull[: end + 1]
    return [(hull[k], hull[k + 1]) for k in range(len(hull) - 1)]


def puiseux_places(g: dict, e_acc: int = 1, depth: int = 0):
    """Places of the germ g(x,y)=0 centred at the origin, as list of (e, count)
    where e = ramification index over the x-line and count = number of Galois-conjugate places.
    g must have g(0,0)=0 and not be divisible by x."""
    g = clean(g)
    if depth > 200:
        raise Unsupported("Puiseux recursion too deep")
    places = []
    if (0, 0) in g:
        return places
    # strip a (single) factor y
    if all(j >= 1 for (i, j) in g):
        g2 = {(i, j - 1): c for (i, j), c in g.items()}
        if all(j >= 1 for (i, j) in g2):
            raise Unsupported("non-reduced: y^2 divides the germ")
        places.append((e_acc, 1))
        g = g2
        if (0, 0) not in g and not any(i == 0 and j == 0 for (i, j) in g):
            pass
        if (0, 0) in g:
            return places
    if any(i == 0 for (i, j) in g) is False:
        raise Unsupported("x divides the germ (vertical line component)")
    for (ia, ja), (ib, jb) in lower_hull_edges(g):
        dI, dJ = ib - ia, ja - jb
        ell = gcd(dI, dJ)
        a, b = dI // ell, dJ // ell
        coef = [g.get((ia + k * a, ja - k * b), Fraction(0)) for k in range(ell + 1)]
        # psi(z) = sum_k coef_k z^{ell-k}
        psi = univ(list(reversed(coef)))
        for q, mu in psi.factor_list()[1]:
            if mu == 1:
                places.append((e_acc * b, q.degree()))
                continue
            if q.degree() != 1:
                raise Unsupported(f"multiple irrational residual root ({q.as_expr()})^{mu}")
            z0 = lin_root(q)
            # choose lam = z0^k, k = -a^{-1} mod b ; kappa = z0^{(1+k a)/b}
            if b == 1:
                k = 0
            else:
                k = (-pow(a, -1, b)) % b
            lam = z0 ** k
            kap = z0 ** ((1 + k * a) // b)
            assert kap ** b == z0 * lam ** a
            new = {}
            for (i, j), c in g.items():
                base = c * lam ** i * kap ** j
                for kk in range(j + 1):
                    key = (b * i + a * j, kk)
                    new[key] = new.get(key, Fraction(0)) + base * comb(j, kk)
            new = clean(new)
            mn = min(i for (i, j) in new)
            new = {(i - mn, j): c for (i, j), c in new.items()}
            places += puiseux_places(new, e_acc * b, depth + 1)
    return places


def shift_dict(f: dict, x0: Fraction, y0: Fraction):
    """f(x + x0, y + y0) as dict."""
    out = {}
    for (i, j), c in f.items():
        for a in range(i + 1):
            for b in range(j + 1):
                key = (a, b)
                out[key] = out.get(key, Fraction(0)) + c * comb(i, a) * comb(j, b) * x0 ** (i - a) * y0 ** (j - b)
    return clean(out)


def fibre_places(f_expr, x0, n):
    """All places over x = x0 : list of (e,count). Checks sum e*count == n."""
    x0s = sp.Rational(x0.numerator, x0.denominator)
    p0 = sp.Poly(sp.expand(f_expr.subs(x, x0s)), y, domain="QQ")
    if p0.degree() != n:
        raise Unsupported("fibre of lower degree: projection not monic in y")
    fd = to_dict(f_expr, x, y)
    places = []
    for q, mu in p0.factor_list()[1]:
        if mu == 1:
            places.append((1, q.degree()))
            continue
        if q.degree() != 1:
            raise Unsupported(f"multiple irrational y-root over x={x0}: {q.as_expr()}^{mu}")
        a, b = q.all_coeffs()
        y0 = Fraction(int(-sp.Rational(b, a).p), int(sp.Rational(b, a).q))
        sub = shift_dict(fd, x0, y0)
        pl = puiseux_places(sub, 1)
        tot = sum(e * c for e, c in pl)
        if tot != mu:
            raise AssertionError(f"Puiseux degree mismatch over x={x0},y={y0}: {tot} != {mu}")
        places += pl
    assert sum(e * c for e, c in places) == n, "fibre degree identity failed"
    return places


def apply_projective(F_expr, M):
    X, Y, Z = sp.symbols("X Y Z")
    sub = {x: M[0][0] * X + M[0][1] * Y + M[0][2] * Z,
           y: M[1][0] * X + M[1][1] * Y + M[1][2] * Z,
           z: M[2][0] * X + M[2][1] * Y + M[2][2] * Z}
    G = sp.expand(F_expr.subs(sub, simultaneous=True))
    return sp.expand(G.subs({X: x, Y: y, Z: z}, simultaneous=True))


def generic_model(F_expr, d):
    """Deterministic fixed-seed search (up to 20,000 integer matrices M with entries in [-2, 2]
    and 0 < |det M| <= 6, raising Unsupported if exhausted) for M such that G = F(M.(x,y,z)) is
    (i) not vanishing at [0:1:0] or [1:0:0] and (ii) G(x,y,0) is a squarefree binary form of
    degree d (i.e. the line at infinity is transversal to C, so x=infinity is not a branch fibre)."""
    Fp = sp.Poly(F_expr, x, y, z, domain="QQ")
    terms = [(m, Fraction(int(c.p), int(c.q))) for m, c in Fp.terms()]

    def ev(P):
        s_ = Fraction(0)
        for (i, j, k), c in terms:
            s_ += c * P[0] ** i * P[1] ** j * P[2] ** k
        return s_

    import random
    rng = random.Random(20261125)  # deterministic
    for _ in range(20000):
        ent = [rng.randint(-2, 2) for _ in range(9)]
        M = [list(ent[0:3]), list(ent[3:6]), list(ent[6:9])]
        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        if det == 0 or abs(det) > 6:
            continue
        c1 = [M[0][0], M[1][0], M[2][0]]
        c2 = [M[0][1], M[1][1], M[2][1]]
        if ev(c2) == 0 or ev(c1) == 0:
            continue
        line = sp.expand(F_expr.subs({x: t * c1[0] + c2[0], y: t * c1[1] + c2[1], z: t * c1[2] + c2[2]},
                                     simultaneous=True))
        pl = sp.Poly(line, t, domain="QQ")
        if pl.degree() != d or sp.discriminant(pl) == 0:
            continue
        return M, apply_projective(F_expr, M)
    raise Unsupported("no suitable generic coordinates among small matrices")


def route_B(f_expr, d=None):
    if d is None:
        d = total_degree(f_expr)
    F = homogenize(f_expr, d)
    M, G = generic_model(F, d)
    g_aff = sp.expand(G.subs(z, 1))
    pg = sp.Poly(g_aff, y)
    n = pg.degree()
    assert n == d
    lc = pg.LC()
    assert not sp.sympify(lc).free_symbols, "leading coefficient in y must be constant"
    disc = sp.Poly(sp.discriminant(g_aff, y), x, domain="QQ")
    # branch data
    R = 0
    fibres = []
    sing_model = affine_singular_points(g_aff)
    sing_deltas = []
    for (xs, ys) in sing_model:
        dl, seq = local_delta(germ_at(G, "Z", (xs, ys)))
        sing_deltas.append({"x0": str(xs), "y0": str(ys), "delta": dl, "mult_seq": seq})
    for q, v in disc.factor_list()[1]:
        if q.degree() == 1:
            a, b = q.all_coeffs()
            x0r = -sp.Rational(b, a)
            x0 = Fraction(int(x0r.p), int(x0r.q))
            pl = fibre_places(g_aff, x0, n)
            Rf = sum(c * (e - 1) for e, c in pl)
            dsum = sum(s["delta"] for s in sing_deltas if sp.Rational(s["x0"]) == x0r)
            ok = (v == Rf + 2 * dsum)
            fibres.append({"x0": str(x0r), "v_disc": int(v), "places(e,count)": pl,
                           "R_fibre": Rf, "delta_over_fibre": dsum, "identity_v=R+2delta": ok})
            if not ok:
                raise AssertionError(f"fibre identity failed at x={x0r}: v={v} R={Rf} delta={dsum}")
            R += Rf
        else:
            if v != 1:
                raise Unsupported(f"irrational branch fibre with v(disc)={v} > 1 (factor {q.as_expr()})")
            fibres.append({"x0": f"roots of {q.as_expr()}", "v_disc": 1, "places(e,count)": [(2, q.degree())],
                           "R_fibre": q.degree(), "delta_over_fibre": 0, "identity_v=R+2delta": True})
            R += q.degree()
    # every singular point's fibre must be among the branch fibres (checked by identity), and
    # no singular point may be missed: compare sum_{fibres} delta with sum over all singular points
    assert sum(f["delta_over_fibre"] for f in fibres) == sum(s["delta"] for s in sing_deltas)
    two_g_minus_2 = -2 * n + R
    assert two_g_minus_2 % 2 == 0
    g = two_g_minus_2 // 2 + 1
    pa = (d - 1) * (d - 2) // 2
    return {"M": M, "n": n, "R": R, "genus_RH": g, "model_sing_deltas": sing_deltas,
            "model_sum_delta": sum(s["delta"] for s in sing_deltas),
            "genus_A_in_model": pa - sum(s["delta"] for s in sing_deltas),
            "deg_disc": disc.degree(), "fibres": fibres}


def certify_abs_irreducible(f_expr, witness):
    """Q-irreducible + a smooth Q-rational point  =>  absolutely irreducible."""
    c, facs = sp.Poly(f_expr, x, y, domain="QQ").factor_list()
    if len(facs) != 1 or facs[0][1] != 1:
        return False, "not Q-irreducible / not reduced"
    x0, y0 = sp.Rational(witness[0]), sp.Rational(witness[1])
    if sp.expand(f_expr.subs({x: x0, y: y0})) != 0:
        return False, "witness not on curve"
    if sp.diff(f_expr, x).subs({x: x0, y: y0}) == 0 and sp.diff(f_expr, y).subs({x: x0, y: y0}) == 0:
        return False, "witness is singular"
    return True, f"Q-irreducible, smooth Q-point {witness}"


def genus_report(f_expr, witness, name=""):
    d = total_degree(f_expr)
    ok_irr, why = certify_abs_irreducible(f_expr, witness)
    A = route_A(f_expr, d)
    B = route_B(f_expr, d)
    agree = (A["genus_A"] == B["genus_RH"] == B["genus_A_in_model"]) and \
            (A["sum_delta"] == B["model_sum_delta"])
    return {"name": name, "f": str(f_expr), "degree": d, "abs_irreducible": ok_irr,
            "irreducibility_certificate": why, "route_A": A, "route_B": B,
            "genus_A": A["genus_A"], "genus_RH": B["genus_RH"], "all_agree": bool(agree and ok_irr)}


if __name__ == "__main__":
    import json
    expr = sp.sympify(sys.argv[1], locals={"x": x, "y": y})
    wit = (sp.Rational(sys.argv[2]), sp.Rational(sys.argv[3]))
    rep = genus_report(expr, wit)
    print(json.dumps(rep, indent=1, default=str))
    sys.exit(0 if rep["all_agree"] else 1)
