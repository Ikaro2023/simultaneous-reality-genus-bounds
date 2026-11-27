"""Local rational Newton-Puiseux resolution above a place of the base line.

Rational Newton-Puiseux in the style of Duval: for an edge of slope -h/q
(gcd(h,q)=1) and an irreducible factor psi of the residual polynomial with root xi,
substitute
        x = xi^v * x1^q,      y = x1^h * (xi^u + y1),      u*q - v*h = 1,
and divide by x1^M.  No q-th roots and no roots of unity are adjoined; only the
residue field grows.  A simple residual factor of degree d on an edge with
denominator q gives d geometric branches of ramification index q (times the
indices accumulated so far).  Every decision uses coefficients that are known
exactly at the working precision; otherwise PrecisionError is raised.

The tree also returns D = sum over ordered pairs of roots of v(y_i - y_j), which
must equal the valuation of the discriminant at the place (end-to-end check).

Generic in the fibre degree: `rows[j]` is the coefficient of (fibre variable)^j
as a polynomial in the base variable.
"""
from fractions import Fraction
from math import gcd

import numpy as np
from flint import fmpz_mod_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from ref_common import P

EXACT = 10 ** 12
_ZX = fmpz_mod_poly_ctx(fmpz_mod_ctx(P))


class PrecisionError(Exception):
    pass


class NeedFullRows(Exception):
    """Raised in lazy mode when a centre is not resolved by its first Newton polygon."""


class Fld:
    def __init__(self, ctx):
        self.K = ctx
        self.RX = fq_default_poly_ctx(ctx)
        self.deg = ctx.degree()


_PRIME = None
_EXT = {}
_BINOM = {}


def prime_field():
    global _PRIME
    if _PRIME is None:
        _PRIME = Fld(fq_default_ctx(P, 1))
    return _PRIME


def el_list(el):
    return [int(c) for c in el.to_list()]


def extend(L, psi):
    """L(xi) for an irreducible psi over L of degree >= 2; returns (L2, emb, emb_poly, xi)."""
    d = psi.degree()
    k = L.deg
    assert d >= 2
    kd = k * d
    if kd not in _EXT:
        _EXT[kd] = Fld(fq_default_ctx(P, kd))
    L2 = _EXT[kd]
    if k == 1:
        def emb(el):
            lst = el_list(el)
            return L2.K(lst[0] if lst else 0)
    else:
        mod = [int(c) for c in L.K.modulus().coeffs()]
        g = L2.RX(mod).roots()[0][0]
        pw = [L2.K(1)]
        for _ in range(k - 1):
            pw.append(pw[-1] * g)

        def emb(el):
            acc = L2.K(0)
            for i, c in enumerate(el_list(el)):
                if c:
                    acc = acc + pw[i] * c
            return acc

    def emb_poly(f, upto=None):
        cs = f.coeffs()
        if upto is not None:
            cs = cs[:upto]
        return L2.RX([emb(c) for c in cs])

    xi = emb_poly(psi).roots()[0][0]
    assert emb_poly(psi)(xi).is_zero()
    return L2, emb, emb_poly, xi


def binom_table(n):
    if n not in _BINOM:
        C = np.zeros((n + 1, n + 1), dtype=np.int64)
        C[:, 0] = 1
        for i in range(1, n + 1):
            C[i, 1:] = (C[i - 1, 1:] + C[i - 1, :-1]) % P
        _BINOM[n] = C
    return _BINOM[n]


def place_expansion(rows_np, h_coeffs, prec):
    """Coefficient series a_j(R0 + x) mod x^prec over the residue field of the place.

    rows_np: integer array (fibre degree + 1, base degree + 1).  h_coeffs: ascending
    coefficients of the monic irreducible polynomial of the place, or None for infinity
    (then x = 1/base variable and each row is reversed)."""
    nrow, width = rows_np.shape
    prec = min(prec, width)
    if h_coeffs is None:
        F = prime_field()
        rows = [F.RX([int(c) for c in rows_np[j, ::-1][:prec]]) for j in range(nrow)]
        return F, rows
    k = len(h_coeffs) - 1
    if k == 1:
        F = prime_field()
        r0 = (-h_coeffs[0] * pow(h_coeffs[1], -1, P)) % P
        pw = np.empty((width, 1), dtype=np.float64)
        cur = 1
        for e in range(width):
            pw[e, 0] = cur
            cur = cur * r0 % P
    else:
        F = Fld(fq_default_ctx(P, modulus=_ZX(h_coeffs)))
        t = F.K.gen()
        pw = np.zeros((width, k), dtype=np.float64)
        cur = F.K(1)
        for e in range(width):
            lst = el_list(cur)
            pw[e, :len(lst)] = lst
            cur = cur * t
    C = binom_table(width - 1)
    coeff = [[None] * prec for _ in range(nrow)]
    for i in range(prec):
        W = (rows_np[:, i:] * C[i:, i]) % P            # (nrow, width - i)
        val = np.mod(W.astype(np.float64) @ pw[:width - i], P).astype(np.int64)
        if k == 1:
            for j in range(nrow):
                coeff[j][i] = int(val[j, 0])
        else:
            for j in range(nrow):
                coeff[j][i] = F.K(val[j].tolist())
    rows = [F.RX(coeff[j]) for j in range(nrow)]
    return F, rows


def cf(f, i):
    return f[i] if 0 <= i <= f.degree() else None


def ordx(f):
    if f.is_zero():
        return None
    for i, c in enumerate(f.coeffs()):
        if not c.is_zero():
            return i
    return None


def taylor_y(rows, beta, upto=None):
    """Coefficients in y of F(x, y + beta) (in-place synthetic division scheme).
    With upto = k only the first k coefficients are computed and returned."""
    c = list(rows)
    n = len(c) - 1
    if beta.is_zero():
        return c if upto is None else c[:upto]
    for i in range(n if upto is None else min(n, upto)):
        for j in range(n - 1, i - 1, -1):
            c[j] = c[j] + c[j + 1] * beta
    return c if upto is None else c[:upto]


def lower_hull(pts):
    hull = []
    for p in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1) > 0:
                break
            hull.pop()
        hull.append(p)
    return hull


def resolve(rows, F, m, prec, depth=0, complete=True):
    """rows: coefficients in y over F.K[x] mod x^prec; y = 0 has multiplicity exactly m in the fibre.
    Returns (branches, D): branches = list of (ramification index, number of geometric branches)."""
    K = F.K
    assert len(rows) > m
    pts = []
    for j in range(m + 1):
        v = ordx(rows[j])
        if v is not None:
            assert v < prec
            pts.append((j, v))
    assert pts and pts[-1] == (m, 0), "centre does not have the announced multiplicity"
    if pts[0][0] != 0:
        raise PrecisionError("constant term invisible")
    assert all(v >= 1 for _, v in pts[:-1])
    hull = lower_hull(pts)
    assert hull[0][0] == 0 and hull[-1] == (m, 0)
    edges = []
    for (a, u), (b, v) in zip(hull, hull[1:]):
        W, Dd = b - a, u - v
        assert W > 0 and Dd > 0
        g = gcd(W, Dd)
        edges.append((a, u, W, Dd, g, W // g, Dd // g))
    D = Fraction(0)
    for i in range(len(edges)):
        for j in range(i + 1, len(edges)):
            si = Fraction(edges[i][3], edges[i][2])
            sj = Fraction(edges[j][3], edges[j][2])
            assert si > sj
            D += 2 * edges[i][2] * edges[j][2] * sj
    branches = []
    node = {"depth": depth, "mult": m, "field_degree": F.deg, "vertices": hull, "edges": []}
    for (a, u, W, Dd, g, q, h) in edges:
        D += Fraction(W * (W - 1) * h, q)
        phi = F.RX([rows[a + k * q][u - k * h] if (u - k * h) <= rows[a + k * q].degree() else K(0)
                    for k in range(g + 1)])
        assert phi.degree() == g and not phi[0].is_zero()
        _, facs = phi.factor()
        assert sum(ps.degree() * e for ps, e in facs) == g
        enode = {"q": q, "h": h, "width": W, "residual": sorted((ps.degree(), e) for ps, e in facs), "children": []}
        for psi, mpsi in facs:
            d = psi.degree()
            if mpsi == 1:
                branches.append((q, d))
                continue
            if not complete:
                raise NeedFullRows()
            M = q * u + h * a
            new_prec = EXACT if prec >= EXACT else q * prec - M
            if new_prec < 1:
                raise PrecisionError("precision exhausted in substitution")
            jmax = len(rows) - 1
            if new_prec < EXACT:
                jmax = min(jmax, (new_prec - 1 + M) // h)
            assert jmax >= mpsi

            def need(j):   # number of x-coefficients of row j that can still matter
                if new_prec >= EXACT:
                    return None
                return max(0, -((-(new_prec + M - h * j)) // q))

            if d == 1:
                xi = -psi[0] / psi[1]
                F2 = F
                src = [rows[j].coeffs()[:need(j)] if need(j) is not None else rows[j].coeffs() for j in range(jmax + 1)]
            else:
                F2, emb, emb_poly, xi = extend(F, psi)
                src = [emb_poly(rows[j], need(j)).coeffs() for j in range(jmax + 1)]
            vv = 0
            while (1 + vv * h) % q:
                vv += 1
            uu = (1 + vv * h) // q
            assert uu * q - vv * h == 1
            xv = xi ** vv
            xu = xi ** uu
            zero = F2.K(0)
            new_rows = []
            for j in range(jmax + 1):
                cs = src[j]
                out = []
                pw = F2.K(1)
                for i, c in enumerate(cs):
                    if not c.is_zero():
                        e = q * i + h * j - M
                        assert e >= 0, "term below the supporting line"
                        if e < new_prec:
                            if len(out) <= e:
                                out.extend([zero] * (e + 1 - len(out)))
                            out[e] = c * pw
                    pw = pw * xv
                new_rows.append(F2.RX(out))
            while len(new_rows) - 1 > mpsi and new_rows[-1].is_zero():
                new_rows.pop()
            shifted = taylor_y(new_rows, xu)
            assert all(shifted[j].is_zero() or shifted[j][0].is_zero() for j in range(mpsi))
            assert not shifted[mpsi][0].is_zero(), "residual multiplicity mismatch"
            sub_br, sub_D, sub_node = resolve(shifted, F2, mpsi, new_prec, depth + 1)
            assert sum(e * nb for e, nb in sub_br) == mpsi
            for e2, n2 in sub_br:
                branches.append((q * e2, d * n2))
            D += d * sub_D
            enode["children"].append({"residual_degree": d, "multiplicity": mpsi, "sub": sub_node})
        node["edges"].append(enode)
    assert sum(e * nb for e, nb in branches) == m
    return branches, D, node


def monic_chart(rows, F):
    n = len(rows) - 1
    K = F.K
    if not rows[n].is_zero() and not rows[n][0].is_zero():
        return "y", rows
    for c in range(0, 64):
        cK = K(c)
        val = K(0)
        for j in range(n, -1, -1):
            val = val * cK + (rows[j][0] if not rows[j].is_zero() else K(0))
        if not val.is_zero():
            break
    else:
        raise RuntimeError("no chart found")
    shifted = taylor_y(rows, K(c)) if c else list(rows)
    return f"1/(y-{c})", shifted[::-1]


def analyze(rows_np, h_coeffs, prec, lazy=False):
    n = rows_np.shape[0] - 1
    exact = prec >= EXACT
    F, rows = place_expansion(rows_np, h_coeffs, rows_np.shape[1] if exact else prec)
    chart, rows = monic_chart(rows, F)
    K = F.K
    f0 = F.RX([r[0] if not r.is_zero() else K(0) for r in rows])
    assert f0.degree() == n
    g = f0.gcd(f0.derivative())
    branches = []
    D = Fraction(0)
    covered = 0
    centres = []
    if g.degree() > 0:
        for psi, mg in g.factor()[1]:
            mu = mg + 1
            d = psi.degree()
            pm = psi
            for _ in range(mu - 1):
                pm = pm * psi
            qq, rr = divmod(f0, pm)
            assert rr.is_zero() and not (qq % psi).is_zero(), "fibre multiplicity"
            if d == 1:
                beta = -psi[0] / psi[1]
                F2 = F
                rows2 = rows
            else:
                F2, emb, emb_poly, beta = extend(F, psi)
                rows2 = [emb_poly(r) for r in rows]
            done = False
            if lazy:
                # only the first mu+1 Taylor coefficients are needed when the first polygon resolves the centre
                try:
                    br, Dp, node = resolve(taylor_y(rows2, beta, mu + 1), F2, mu, EXACT if exact else prec, complete=False)
                    done = True
                except NeedFullRows:
                    pass
            if not done:
                shifted = taylor_y(rows2, beta)
                br, Dp, node = resolve(shifted, F2, mu, EXACT if exact else prec)
            for e, nb in br:
                branches.append((e, nb * d))
            D += d * Dp
            covered += d * mu
            centres.append({"residue_degree": d, "fibre_multiplicity": mu,
                            "branches": sorted(br, reverse=True), "disc_contribution": str(Dp), "tree": node})
    if n - covered:
        branches.append((1, n - covered))
    assert sum(e * nb for e, nb in branches) == n
    assert D.denominator == 1
    D = int(D)
    dP = sum((e - 1) * nb for e, nb in branches)
    assert (D - dP) % 2 == 0 and D - dP >= 0
    ram = []
    for e, nb in branches:
        if e > 1:
            ram.extend([e] * nb)
    return {"deg_P": 1 if h_coeffs is None else len(h_coeffs) - 1, "chart": chart, "v_disc_from_tree": D,
            "d_P": dP, "delta_P": (D - dP) // 2, "geometric_places_above": sum(nb for _, nb in branches),
            "ramified_indices": sorted(ram, reverse=True), "centres": centres}


def resolve_place(rows_np, h_coeffs, prec0=16, lazy=False):
    prec = prec0
    while True:
        try:
            info = analyze(rows_np, h_coeffs, prec, lazy)
            info["precision"] = "exact" if prec >= EXACT else prec
            return info
        except PrecisionError:
            if prec >= EXACT:
                raise
            prec *= 2
            if prec > rows_np.shape[1]:
                prec = EXACT
