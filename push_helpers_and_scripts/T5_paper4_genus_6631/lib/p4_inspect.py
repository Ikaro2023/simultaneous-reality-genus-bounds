"""Obstruction classification at a centre: branch values of t-bar (and tau-bar) and the
reduced stationary quintic F(z) = (z - R) F_*(z) at the residue point of each branch."""
import sys
sys.dont_write_bytecode = True
import sympy as sp
from p4_common import P, N_B
from p4_puiseux import ordx, extend
from p4_branches import extract_branches, eval_on_br
from p4_lemmas import fstar_symbolic, z as Z_, R as R_, b as B_, t as T_, s as S_

_F, _f, _phi, _alpha = fstar_symbolic()
_Fpoly = sp.Poly(sp.expand(_F), Z_)
# F = F0 + b Fb + t Ft, coefficients in Z[R]
def _split(expr):
    e = sp.expand(expr)
    return [sp.Poly(sp.expand(e.coeff(B_, 0).coeff(T_, 0)), R_), sp.Poly(sp.expand(e.coeff(B_, 1)), R_), sp.Poly(sp.expand(e.coeff(T_, 1)), R_)]
FCO = [_split(_Fpoly.coeff_monomial(Z_**i)) for i in range(6)]          # finite R
FCO_inf = []
for i in range(6):
    parts = []
    for pr in FCO[i]:
        ex = sp.expand(sp.cancel(S_**5 * pr.as_expr().subs(R_, 1/S_)))
        parts.append(sp.Poly(ex, S_))
    FCO_inf.append(parts)


def _ev(poly, x, K):
    acc = K(0)
    for c in poly.all_coeffs():          # highest degree first (Horner)
        acc = acc * x + K(int(c) % P)
    return acc


def reduced_quintic(K, r0, b0, t0, binf=False):
    """Coefficients (ascending) of the reduced, normalised F(z) at the residue point.
    r0 None -> R = inf (s^5 F at s = 0); binf -> F/b with t0 meaning (t/b)(centre)."""
    out = []
    for i in range(6):
        if r0 is None:
            p0, pb, pt = (_ev(pr, K(0), K) for pr in FCO_inf[i])
        else:
            p0, pb, pt = (_ev(pr, r0, K) for pr in FCO[i])
        out.append(pb + pt * t0 if binf else p0 + pb * b0 + pt * t0)
    return out


def classify(K, RX, coeffs, r0):
    while len(coeffs) > 1 and coeffs[-1].is_zero():
        coeffs = coeffs[:-1]
    if all(c.is_zero() for c in coeffs):
        return "F identically 0 (degenerate)"
    Fp = RX(coeffs)
    deg = Fp.degree()
    tags = []
    if deg < 5:
        tags.append(f"inf^{5 - deg}")
    PQ = RX([K(625), K(0), K(14), K(0), K(1)])
    for fac, m in Fp.factor()[1]:
        if fac.degree() == 1:
            x = -fac[0] / fac[1]
            if x.is_zero():
                tg = "0"
            elif x == K(25):
                tg = "25"
            elif PQ(x).is_zero():
                tg = "PQroot"
            elif r0 is not None and x == r0:
                tg = "R"
            else:
                tg = "reg"
            tags.append(f"{tg}^{m}")
        else:
            g = fac.gcd(PQ)
            tags.append(f"{'PQpair' if g.degree() == fac.degree() else 'deg' + str(fac.degree())}^{m}")
    return " ".join(sorted(tags))


def branch_values(C_rows, F2, mu, num_rows, den_rows_list, s_prec=24):
    """Constant terms on each branch of num/den (den = product of row-families)."""
    out = []
    for br in extract_branches(C_rows, F2, mu, s_prec):
        FL = br["F"]
        n = eval_on_br(num_rows, br, s_prec)
        d = None
        for dr in den_rows_list:
            e = eval_on_br(dr, br, s_prec)
            d = e if d is None else d * e
        vn, vd = ordx(n), ordx(d)
        if vn is None:
            out.append((br, FL, FL.K(0), None))
            continue
        out.append((br, FL, (n[vd] / d[vd]) if vn == vd else (FL.K(0) if vn > vd else None), vn - vd))
    return out


def branch_orders(C, el, E_sh, mu, s_prec=None):
    """Orders (in the branch uniformiser) of a Laurent element on every branch of the centre."""
    ps, c, vp = el
    s_prec = s_prec or 24
    out = []
    for br in extract_branches(E_sh, C.F, mu, s_prec):
        val = eval_on_br([C.RX(ci.coeffs()[:vp]) for ci in c], br, s_prec)
        q = br["q_tot"]
        v = ordx(val)
        if v is not None and v >= min(s_prec, vp * q):
            v = None
        if v is None:
            # T5 hardening (Codex sec. 6, item 5): an unresolved numerator order only proves
            # order >= min(s_prec, vp*q) - ps*q; report that certified lower bound instead of None.
            out.append(("ge", min(s_prec, vp * q) - ps * q))
        else:
            out.append(v - ps * q)
    return out


def orders_nonneg(bo):
    """True iff every entry certifies a nonnegative order (exact, or a lower bound >= 0)."""
    return all((o[1] >= 0) if isinstance(o, tuple) else (o >= 0) for o in bo)
