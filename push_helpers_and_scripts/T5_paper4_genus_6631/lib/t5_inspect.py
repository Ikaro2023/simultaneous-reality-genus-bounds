"""T5 diagnostic tool: special-branch Newton polygons of the translated quartic.

On every special branch through a centre (branch parameter s), t-bar (t/b-bar at b = inf) is
the Laurent series N/(D0 E_b) and f_i = A_i(R) + B_i(R) b + C_i(R) t.  For a cluster point c
(c = 'R' means the moving singleton R(s)), the Newton polygon of F_*(c + w) in w over F_L((s))
gives the s-orders of the quartic roots near c.  DIAGNOSTIC ONLY (special fibre): nothing here is
credited; it guides which arithmetic lemma to prove.
"""
import sys
sys.dont_write_bytecode = True
from math import comb
from fractions import Fraction
from p4_common import P
from p4_branches import extract_branches, eval_on_br
from p4_puiseux import ordx
from p4_gens import TRIP


def ser_inv(RX, K, d, n):
    v = ordx(d)
    cs = d.coeffs()[v:]
    i0 = K(1) / cs[0]
    out = [i0] + [K(0)] * (n - 1)
    for k in range(1, n):
        acc = K(0)
        for i in range(1, min(k + 1, len(cs))):
            acc = acc + cs[i] * out[k - i]
        out[k] = -i0 * acc
    return v, RX(out)


def lower_hull(pts):
    pts = sorted(pts)
    hull = []
    for p_ in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (p_[0] - x1) >= (p_[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(p_)
    return hull


def newton_slopes(vals):
    """vals[k] = order of the w^k coefficient (None = 0).  Returns list of (root order, count)."""
    pts = [(k, v) for k, v in enumerate(vals) if v is not None]
    h = lower_hull(pts)
    out = []
    for (x1, y1), (x2, y2) in zip(h, h[1:]):
        out.append((Fraction(y1 - y2, x2 - x1), x2 - x1))
    return out


def branch_quartics(C_rows, F2, mu, num_rows, den_rows, r0, b0, binf, n=40, centres=()):
    """For each branch: s-orders of f_i and Newton slopes of F_*(c + w) for c in centres.
    centres: list of ('R',) or ('const', value in base field)."""
    res = []
    for br in extract_branches(C_rows, F2, mu, n + 20):
        FL = br["F"]; RX, K = FL.RX, FL.K
        nn = eval_on_br(num_rows, br, n + 20)
        dd = None
        for dr in den_rows:
            e = eval_on_br(dr, br, n + 20)
            dd = e if dd is None else (dd * e) % RX([K(0)] * (n + 20) + [K(1)])
        vd, dinv = ser_inv(RX, K, dd, n + 20)
        smod = RX([K(0)] * (n + 20) + [K(1)])
        tser = (nn * dinv) % smod             # t = s^(-vd) * tser
        sh = vd                               # Laurent shift
        u = br["u_s"]; y = br["y_s"]
        emb = br["emb"]
        rr = emb(r0) if r0 is not None else None

        def Rpoly(coeffs):
            # A(r0 + u(s)) as series
            acc = RX([])
            for c in reversed(coeffs):
                acc = (acc * (RX([rr]) + u) + RX([K(c)])) % smod
            return acc
        # f_i * s^sh  (common Laurent shift)
        spow = RX([K(0)] * sh + [K(1)])
        fs = []
        for A, Bc, Cc in TRIP:
            Aa, Bb, Cs = Rpoly(A), Rpoly(Bc), Rpoly(Cc)
            if binf:
                # f_i / b = A y + B + C (t/b) ; y = 1/b
                e = (Aa * y + Bb) % smod
            else:
                e = (Aa + Bb * (RX([emb(b0)]) + y)) % smod
            fs.append(((e * spow) + Cs * tser) % smod)
        rec = {"q": br["q_tot"], "t_order": (ordx(nn) or 0) - vd, "f_orders": [None if ordx(f) is None else ordx(f) - sh for f in fs]}
        sl = {}
        for cname, cval in centres:
            if cname == "R":
                cs = (RX([rr]) + u) % smod
            else:
                cs = RX([emb(cval)])
            pw = [RX([K(1)])]
            for _ in range(4):
                pw.append((pw[-1] * cs) % smod)
            g = []
            for k in range(5):
                acc = RX([])
                for i in range(k, 5):
                    acc = acc + fs[i] * pw[i - k] * comb(i, k)
                g.append(acc % smod)
            vals = [ordx(x) for x in g]
            sl[cname if cname == "R" else str(cval)] = [(str(a), m) for a, m in newton_slopes(vals)]
        rec["slopes"] = sl
        res.append(rec)
    return res
