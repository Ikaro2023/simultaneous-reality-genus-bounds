"""Exact local algebra at a singular centre of E_p (P4-06).

A centre is the point (u, y) = (0, 0) of a plane germ E(u, y) = 0 over a finite field L,
with E(0, y) of exact order mu in y.  By Weierstrass preparation the completed local ring
is  A_c = L[[u]][y]/(W),  W = y^mu + sum_{i<mu} w_i(u) y^i,  free over L[[u]] on 1..y^(mu-1).

An element of the total ring of fractions is stored exactly as

        x = u^(-ps) * sum_{i<mu} c_i(u) y^i ,     c_i in L[u] known exactly mod u^vp.

Because A_c is free over L[[u]] on the y-power basis, x is in A_c iff ps = 0 after
normalisation, and the L-span of the principal parts (u^-1 ... u^-ps parts of the c_i)
of a family of elements computes dim_L(S/A_c) of the A_c-module S they span.
All counts produced here are certified LOWER bounds: each counted vector is the principal
part of an explicitly constructed element (no element is guessed).
"""
import numpy as np
from p4_common import P
from p4_puiseux import ordx, el_list


class PrecisionExhausted(Exception):
    pass


def rx_xgcd(RX, K, A, B):
    old_r, r = A, B
    old_s, s = RX([K(1)]), RX([])
    while not r.is_zero():
        q, rem = divmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, old_s - q * s
    lc_inv = K(1) / old_r[old_r.degree()]
    return old_r * lc_inv, old_s * lc_inv


class Centre:
    def __init__(self, F, E_rows, mu, prec, max_ypow=None):
        self.F, self.K, self.RX = F, F.K, F.RX
        self.mu, self.prec = mu, prec
        K, RX = self.K, self.RX
        n = len(E_rows) - 1
        self.umod = RX([K(0)] * prec + [K(1)])
        # Hensel lift of E(0,y) = y^mu Q0(y) to E = W * Q mod u^prec (y-polys indexed by u-degree)
        E_by_u = [RX([E_rows[j][k] if k <= E_rows[j].degree() else K(0) for j in range(n + 1)]) for k in range(prec)]
        y_mu = RX([K(0)] * mu + [K(1)])
        Q0, rem0 = divmod(E_by_u[0], y_mu)
        assert rem0.is_zero() and not Q0[0].is_zero(), "E(0,y) does not have exact order mu"
        g, inv_Q0 = rx_xgcd(RX, K, Q0, y_mu)
        assert g.degree() == 0
        inv_Q0 = inv_Q0 % y_mu
        Wu = [y_mu] + [RX([]) for _ in range(prec - 1)]
        Qu = [Q0] + [RX([]) for _ in range(prec - 1)]
        for k in range(1, prec):
            acc = E_by_u[k]
            for i in range(1, k):
                if not Wu[i].is_zero() and not Qu[k - i].is_zero():
                    acc = acc - Wu[i] * Qu[k - i]
            Wk = (acc * inv_Q0) % y_mu
            Qk, zr = divmod(acc - Wk * Q0, y_mu)
            assert zr.is_zero()
            Wu[k], Qu[k] = Wk, Qk
        # w_i(u)
        self.w = [RX([Wu[k][i] if i <= Wu[k].degree() else K(0) for k in range(prec)]) for i in range(mu)]
        for i in range(mu):
            assert self.w[i].is_zero() or self.w[i][0].is_zero(), "W not distinguished"
        # y^k mod W for k < max_ypow
        top = max(2 * mu - 1, (max_ypow or 0))
        self.ypow = []
        cur = [RX([K(1)])] + [RX([]) for _ in range(mu - 1)]
        for k in range(top):
            self.ypow.append(cur)
            # multiply by y
            hi = cur[mu - 1]
            nxt = [RX([])] + cur[:mu - 1]
            if not hi.is_zero():
                nxt = [(nxt[i] - hi * self.w[i]) % self.umod for i in range(mu)]
            cur = nxt

    def tr(self, s, n):
        # T5 performance (semantics unchanged): native truncation s mod u^n instead of building the
        # modulus u^n as an n-term Python list on every call.
        return s.truncate(n) if s.degree() >= n else s

    # ---------- construction ----------
    def from_rows(self, rows_y, n=None):
        """sum_j rows_y[j](u) y^j  as an element (0, c, n)."""
        n = self.prec if n is None else n
        # T5 hardening (Codex P4-06 audit sec. 6, item 1): the y-power table is only exact
        # modulo u^prec, so a requested precision above prec would fabricate principal parts.
        assert 0 < n <= self.prec, f"from_rows precision {n} outside (0, {self.prec}]"
        RX, mu = self.RX, self.mu
        assert len(rows_y) <= len(self.ypow), "ypow table too short"
        c = [RX([]) for _ in range(mu)]
        for j, r in enumerate(rows_y):
            r = self.tr(r, n)
            if r.is_zero():
                continue
            yp = self.ypow[j]
            for i in range(mu):
                if not yp[i].is_zero():
                    c[i] = c[i] + r * yp[i]
        c = [self.tr(ci, n) for ci in c]
        return (0, c, n)

    def series(self, s):
        RX = self.RX
        return (0, [self.tr(s, self.prec)] + [RX([]) for _ in range(self.mu - 1)], self.prec)

    def const(self, k):
        return self.series(self.RX([k]))

    def u_pow(self, e):
        K, RX = self.K, self.RX
        if e >= 0:
            return (0, [RX([K(0)] * e + [K(1)])] + [RX([]) for _ in range(self.mu - 1)], self.prec)
        return (-e, [RX([K(1)])] + [RX([]) for _ in range(self.mu - 1)], self.prec)

    def y_el(self):
        K, RX = self.K, self.RX
        c = [RX([]) for _ in range(self.mu)]
        if self.mu > 1:
            c[1] = RX([K(1)])
        else:
            # T5 hardening (Codex sec. 6, item 2): for mu = 1, y = -w_0(u) in A_c.
            c = [(-self.w[0]) % self.umod]
        return (0, c, self.prec)

    # ---------- arithmetic ----------
    def norm(self, el):
        ps, c, vp = el
        if vp <= 0:
            raise PrecisionExhausted("element has no valid precision")
        c = [self.tr(ci, vp) for ci in c]
        if ps <= 0:
            if ps < 0:
                sh = self.RX([self.K(0)] * (-ps) + [self.K(1)])
                c = [self.tr(ci * sh, vp - ps) for ci in c]
                return (0, c, vp - ps)
            return (0, c, vp)
        z = min([ordx(ci) for ci in c if not ci.is_zero()] or [vp])
        z = min(z, ps, vp)
        if z > 0:
            c = [self.RX(ci.coeffs()[z:]) if not ci.is_zero() else ci for ci in c]
        return (ps - z, c, vp - z)

    def add(self, a, b, cb=None):
        ps = max(a[0], b[0])
        RX, K = self.RX, self.K
        def lift(e):
            sh = ps - e[0]
            if sh == 0:
                return e[1], e[2]
            m = RX([K(0)] * sh + [K(1)])
            return [ci * m for ci in e[1]], e[2] + sh
        ca, va = lift(a)
        cbb, vb = lift(b)
        vp = min(va, vb)
        if cb is not None:
            cbb = [ci * cb for ci in cbb]
        return self.norm((ps, [ca[i] + cbb[i] for i in range(self.mu)], vp))

    def sub(self, a, b):
        return self.add(a, b, self.K(-1))

    def scal(self, a, k):
        return self.norm((a[0], [ci * k for ci in a[1]], a[2]))

    def mul(self, a, b):
        vp = min(a[2], b[2])
        mu, RX = self.mu, self.RX
        prod = [RX([]) for _ in range(2 * mu - 1)]
        for i in range(mu):
            ai = a[1][i]
            if ai.is_zero():
                continue
            ai = self.tr(ai, vp)
            for j in range(mu):
                bj = b[1][j]
                if not bj.is_zero():
                    # T5 performance (semantics unchanged): mul_low(., vp) == (ai * bj) mod u^vp
                    prod[i + j] = prod[i + j] + ai.mul_low(bj, vp)
        # T5 hardening (Codex P4-06 sec. 6, item 1, synced from T1_audit_closure/p4_alg_hardened.py):
        # ypow[k] is exact only mod u^prec, so pk * ypow[k] is exact only mod u^(ord pk + prec).
        eff_vp = vp
        for k in range(mu, 2 * mu - 1):
            pk = prod[k]
            if not pk.is_zero():
                vk = ordx(pk)
                if vk is not None and vk + self.prec < eff_vp:
                    eff_vp = vk + self.prec
        c = [self.tr(prod[i], eff_vp) for i in range(mu)]
        for k in range(mu, 2 * mu - 1):
            pk = self.tr(prod[k], eff_vp)
            if pk.is_zero():
                continue
            yp = self.ypow[k]
            for i in range(mu):
                if not yp[i].is_zero():
                    c[i] = c[i] + pk.mul_low(yp[i], eff_vp)
        return self.norm((a[0] + b[0], c, eff_vp))

    def shift(self, a, e):
        """multiply by u^e."""
        return self.norm((a[0] - e, a[1], a[2]))

    def is_zero_to_prec(self, a):
        return all(ci.is_zero() for ci in a[1])

    # ---------- exact division ----------
    def div(self, num, den, pole_bound):
        """x with den*x = num, assuming u^pole_bound * (D0^-1 N0) in A_c (else AssertionError)."""
        if pole_bound < 0:
            raise ValueError(f"pole_bound must be >= 0, got {pole_bound}")
        K, RX, mu = self.K, self.RX, self.mu
        a, D0, vD = den
        b, N0, vN = num
        n = min(vD, vN)
        cols = []
        for j in range(mu):
            # T5 hardening (synced): ypow[j] is exact only mod u^prec.
            cj = self.mul((0, D0, n), (0, self.ypow[j], min(n, self.prec)))
            assert cj[0] == 0
            cols.append([self.tr(ci, cj[2]) for ci in cj[1]])
            if cj[2] < n:
                n = cj[2]
        umod = RX([K(0)] * n + [K(1)])
        ud = RX([K(0)] * pole_bound + [K(1)])
        rhs = [(self.tr(N0[i], n) * ud) % umod for i in range(mu)]
        M = [[self.tr(cols[j][i], n) for j in range(mu)] + [rhs[i]] for i in range(mu)]
        perm = list(range(mu))

        def inv_unit(s, m):
            # inverse of the unit power series s modulo u^m.  T5 performance (semantics unchanged):
            # flint's native inverse_series_trunc replaces the former O(m^2) Python recurrence
            # (equivalence tested in t5_engine_regression.py / logs/engine_regression.json).
            sc = s.coeffs()
            assert sc and not sc[0].is_zero()
            return s.inverse_series_trunc(m)

        piv = []
        for st in range(mu):
            best, rc = None, None
            for r in range(st, mu):
                for c in range(st, mu):
                    v = ordx(M[r][c])
                    if v is not None and (best is None or v < best):
                        best, rc = v, (r, c)
            if best is None or best >= n:
                raise PrecisionExhausted("denominator singular to working precision")
            r, c = rc
            M[st], M[r] = M[r], M[st]
            if c != st:
                perm[st], perm[c] = perm[c], perm[st]
                for rr in range(mu):
                    M[rr][st], M[rr][c] = M[rr][c], M[rr][st]
            piv.append(best)
            ipu = inv_unit(RX(M[st][st].coeffs()[best:]), n - best)
            for r2 in range(st + 1, mu):
                vr = ordx(M[r2][st])
                if vr is None or vr >= n:
                    M[r2][st] = RX([])
                    continue
                ratio = (RX(M[r2][st].coeffs()[best:]) * ipu) % RX([K(0)] * (n - best) + [K(1)])
                M[r2][st] = RX([])
                for c2 in range(st + 1, mu + 1):
                    if not M[st][c2].is_zero():
                        M[r2][c2] = (M[r2][c2] - ratio * M[st][c2]) % umod
        sol = [None] * mu
        vpv = n
        for st in range(mu - 1, -1, -1):
            pv = piv[st]
            top = min(n, vpv + pv)
            tm = RX([K(0)] * top + [K(1)])
            acc = M[st][mu] % tm
            for c2 in range(st + 1, mu):
                if not M[st][c2].is_zero():
                    acc = (acc - M[st][c2] * sol[c2]) % tm
            va = ordx(acc)
            assert va is None or va >= pv, "quotient pole order exceeds asserted bound"
            vpv = top - pv
            if vpv < 1:
                raise PrecisionExhausted("precision exhausted in back substitution")
            accs = RX(acc.coeffs()[pv:top]) if va is not None else RX([])
            sol[st] = (accs * inv_unit(RX(M[st][st].coeffs()[pv:]), vpv)) % RX([K(0)] * vpv + [K(1)])
        Y = [None] * mu
        for j in range(mu):
            Y[perm[j]] = sol[j]
        y_el = self.norm((pole_bound, Y, vpv))      # = D0^-1 N0
        x = self.shift(y_el, a - b)                 # num = u^-b N0, den = u^-a D0
        chk = self.sub(self.mul(den, x), num)
        assert self.is_zero_to_prec(chk), "division check failed"
        return x


def principal_vectors(C, el, K_pole, d_ext, xi_pows):
    ps, c, vp = el
    if ps == 0:
        return []
    if ps > K_pole:
        raise PrecisionExhausted(f"pole order {ps} > representation bound {K_pole}")
    if vp < ps:
        raise PrecisionExhausted("principal part not known exactly")
    mu, K = C.mu, C.K
    kv = []
    nz = False
    for m in range(1, K_pole + 1):
        for i in range(mu):
            if m <= ps:
                k = ps - m
                v = c[i][k] if k <= c[i].degree() else K(0)
            else:
                v = K(0)
            nz = nz or not v.is_zero()
            kv.append(v)
    if not nz:
        return []
    out = []
    for xp in xi_pows:
        arr = np.zeros(K_pole * mu * d_ext, dtype=np.int64)
        for idx, v in enumerate(kv):
            if not v.is_zero():
                lst = el_list(v * xp if d_ext > 1 else v)
                arr[idx * d_ext: idx * d_ext + len(lst)] = lst
        out.append(arr)
    return out


def span_gain(C, gens, delta0, K_pole):
    """Certified lower bound for dim_L(A_c[gens]/A_c), capped at delta0."""
    K = C.K
    d_ext = C.F.deg
    xi_pows = [K(1)]
    if d_ext > 1:
        g = K.gen()
        for _ in range(d_ext - 1):
            xi_pows.append(xi_pows[-1] * g)
    mults = [C.u_pow(1), C.y_el()] + list(gens)
    target = delta0 * d_ext
    piv = {}
    queue = list(gens)
    qi = 0
    while qi < len(queue) and len(piv) < target:
        cand = queue[qi]
        qi += 1
        added = False
        for arr in principal_vectors(C, cand, K_pole, d_ext, xi_pows):
            nzv = np.flatnonzero(arr)
            while nzv.size and int(nzv[0]) in piv:
                c0 = int(nzv[0])
                arr = (arr - int(arr[c0]) * piv[c0]) % P
                nzv = np.flatnonzero(arr)
            if nzv.size:
                c0 = int(nzv[0])
                piv[c0] = (arr * pow(int(arr[c0]), -1, P)) % P
                added = True
        assert len(piv) <= target, "span exceeds plane delta: inconsistent data"
        if added and len(piv) < target:
            for g in mults:
                queue.append(C.mul(cand, g))
    assert len(piv) % d_ext == 0
    return len(piv) // d_ext


def principal_prefix(C, el, K_pole, d_ext, xi_pows):
    """principal_vectors(C, el, K_pole, ...) restricted to its first ps*mu*d_ext entries.
    In the full-length vectors every entry with index >= ps*mu*d_ext (pole slots m > ps) is 0, so
    this is the same vector without its zero tail (T5 performance; identical layout and checks)."""
    ps, c, vp = el
    if ps == 0:
        return []
    if ps > K_pole:
        raise PrecisionExhausted(f"pole order {ps} > representation bound {K_pole}")
    if vp < ps:
        raise PrecisionExhausted("principal part not known exactly")
    mu, K = C.mu, C.K
    kv = []
    nz = False
    for m in range(1, ps + 1):
        k = ps - m
        for i in range(mu):
            v = c[i][k] if k <= c[i].degree() else K(0)
            nz = nz or not v.is_zero()
            kv.append(v)
    if not nz:
        return []
    out = []
    for xp in xi_pows:
        arr = np.zeros(ps * mu * d_ext, dtype=np.int64)
        for idx, v in enumerate(kv):
            if not v.is_zero():
                lst = el_list(v * xp if d_ext > 1 else v)
                arr[idx * d_ext: idx * d_ext + len(lst)] = lst
        out.append(arr)
    return out


def span_gain_lazy(C, gens, delta0, K_pole):
    """Same algorithm and same processing order as span_gain, but products are formed only
    when popped from the queue (T5 RAM-safety variant).  Returns the identical rank.
    T5 performance: vectors are kept only on the prefix [0, Lcur) that can be nonzero
    (Lcur = mu*d_ext*max pole seen); every vector of span_gain vanishes beyond Lcur, so all
    reductions/pivots are identical to the full-length computation."""
    K = C.K
    d_ext = C.F.deg
    xi_pows = [K(1)]
    if d_ext > 1:
        g = K.gen()
        for _ in range(d_ext - 1):
            xi_pows.append(xi_pows[-1] * g)
    mults = [C.u_pow(1), C.y_el()] + list(gens)
    target = delta0 * d_ext
    piv = {}
    queue = [(None, i) for i in range(len(gens))]      # (parent element, multiplier index)
    qi = 0
    Lcur = 0
    while qi < len(queue) and len(piv) < target:
        par, k = queue[qi]
        queue[qi] = None
        qi += 1
        cand = gens[k] if par is None else C.mul(par, mults[k])
        added = False
        for arr in principal_prefix(C, cand, K_pole, d_ext, xi_pows):
            L = arr.shape[0]
            if L > Lcur:
                for c0 in piv:
                    piv[c0] = np.concatenate([piv[c0], np.zeros(L - Lcur, dtype=np.int64)])
                Lcur = L
            elif L < Lcur:
                arr = np.concatenate([arr, np.zeros(Lcur - L, dtype=np.int64)])
            nzv = np.flatnonzero(arr)
            while nzv.size and int(nzv[0]) in piv:
                c0 = int(nzv[0])
                arr = (arr - int(arr[c0]) * piv[c0]) % P
                nzv = np.flatnonzero(arr)
            if nzv.size:
                c0 = int(nzv[0])
                piv[c0] = (arr * pow(int(arr[c0]), -1, P)) % P
                added = True
        assert len(piv) <= target, "span exceeds plane delta: inconsistent data"
        if added and len(piv) < target:
            for j in range(len(mults)):
                queue.append((cand, j))
    assert len(piv) % d_ext == 0
    return len(piv) // d_ext
