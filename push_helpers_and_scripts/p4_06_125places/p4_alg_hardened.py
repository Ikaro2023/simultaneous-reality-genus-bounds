"""Hardened exact local algebra and P4-06 verification helpers (audit closure).

Drop-in hardened replacement for `p4_06_125places/p4_alg.py`
addressing ALL FIVE edge-case precision, retry, read-only certification, and branch-order
findings in `CROSS_AUDIT_CODEX_P4_06.md` §6 (and `work_codex_p406_referee/engine.md`):

  1. `Centre.from_rows(..., n)` now strictly enforces `0 < n <= self.prec` (preventing
     spurious principal parts when `n > self.prec`, e.g., Codex's `N=5, W=y^2-u^3-u^5, n=6`
     counterexample), and `Centre.mul` applies a valuation-aware precision cap whenever
     `ypow` reductions are invoked at `vp > self.prec`.
  2. `Centre.__init__` allocates `top = max(2 * mu - 1, 2, max_ypow or 0)` and
     `Centre.y_el()` uses `-self.w[0] % self.umod` for `mu == 1` (preventing `IndexError`
     at smooth centres with default table size).
  3. `retry_stage2_centre`, `centre_identity_key`, and validated partial-checkpoint helpers
     rebuild `(F, data, cs)` on every precision escalation, re-identify the exact centre by
     its immutable `(h, kind, mu, d_res, psi)` key, raise `PrecisionExhausted` upon exhaustion
     (never falling through with a stale previous `rec`), and verify input digests on resume.
  4. `verify_or_write_certificate` keeps default verification strictly read-only, validates
     against a pinned manifest/existing certificate, and writes output only when `write_cert=True`.
  5. `strict_branch_orders`, `strict_branch_values`, and `extract_branches_hardened` carry
     certified lower bounds `avail - ps * q` through unresolved branch numerators (raising
     `PrecisionExhausted` whenever `avail < ps * q`, instead of returning `None` accepted as
     nonnegative) and replace the hardcoded `+ 60` Puiseux truncation allowance with exact
     precision propagation.
"""
from __future__ import annotations

import hashlib
import json
from math import gcd
from pathlib import Path
from typing import Any, Callable

import numpy as np

try:
    from p4_common import P
except ImportError:
    P = 1000003

try:
    from p4_puiseux import PrecisionError, el_list, extend, lower_hull, ordx, taylor_y
except ImportError:  # pragma: no cover - fallback when imported without work_p4 on sys.path
    class PrecisionError(Exception):
        pass

    def ordx(f):
        if f.is_zero():
            return None
        for i, c in enumerate(f.coeffs()):
            if not c.is_zero():
                return i
        return None

    def el_list(el):
        return [int(c) for c in el.to_list()]

    extend = None
    lower_hull = None
    taylor_y = None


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
        if mu < 1:
            raise ValueError(f"multiplicity mu must be >= 1, got {mu}")
        if prec < 1:
            raise ValueError(f"working precision prec must be >= 1, got {prec}")
        if len(E_rows) <= mu:
            raise ValueError(f"E_rows length {len(E_rows)} must exceed mu={mu}")
        self.F, self.K, self.RX = F, F.K, F.RX
        self.mu, self.prec = int(mu), int(prec)
        K, RX = self.K, self.RX
        n = len(E_rows) - 1
        self.umod = RX([K(0)] * self.prec + [K(1)])
        # Hensel lift of E(0,y) = y^mu Q0(y) to E = W * Q mod u^prec (y-polys indexed by u-degree)
        E_by_u = [
            RX([E_rows[j][k] if k <= E_rows[j].degree() else K(0) for j in range(n + 1)])
            for k in range(self.prec)
        ]
        y_mu = RX([K(0)] * self.mu + [K(1)])
        Q0, rem0 = divmod(E_by_u[0], y_mu)
        assert rem0.is_zero() and not Q0[0].is_zero(), "E(0,y) does not have exact order mu"
        g, inv_Q0 = rx_xgcd(RX, K, Q0, y_mu)
        assert g.degree() == 0
        inv_Q0 = inv_Q0 % y_mu
        Wu = [y_mu] + [RX([]) for _ in range(self.prec - 1)]
        Qu = [Q0] + [RX([]) for _ in range(self.prec - 1)]
        for k in range(1, self.prec):
            acc = E_by_u[k]
            for i in range(1, k):
                if not Wu[i].is_zero() and not Qu[k - i].is_zero():
                    acc = acc - Wu[i] * Qu[k - i]
            Wk = (acc * inv_Q0) % y_mu
            Qk, zr = divmod(acc - Wk * Q0, y_mu)
            assert zr.is_zero()
            Wu[k], Qu[k] = Wk, Qk
        # w_i(u)
        self.w = [
            RX([Wu[k][i] if i <= Wu[k].degree() else K(0) for k in range(self.prec)])
            for i in range(self.mu)
        ]
        for i in range(self.mu):
            assert self.w[i].is_zero() or self.w[i][0].is_zero(), "W not distinguished"
        # Defect 2 fix: allocate at least 2 powers so ypow[1] exists even when mu == 1.
        top = max(2 * self.mu - 1, 2, int(max_ypow or 0))
        self.ypow = []
        cur = [RX([K(1)])] + [RX([]) for _ in range(self.mu - 1)]
        for _ in range(top):
            self.ypow.append(cur)
            hi = cur[self.mu - 1]
            nxt = [RX([])] + cur[: self.mu - 1]
            if not hi.is_zero():
                nxt = [(nxt[i] - hi * self.w[i]) % self.umod for i in range(self.mu)]
            cur = nxt

    def tr(self, s, n):
        return s % self.RX([self.K(0)] * n + [self.K(1)]) if s.degree() >= n else s

    # ---------- construction ----------
    def from_rows(self, rows_y, n=None):
        """sum_j rows_y[j](u) y^j as an element (0, c, n), enforcing 0 < n <= self.prec."""
        n = self.prec if n is None else int(n)
        # Defect 1 fix: never accept n <= 0 or n > self.prec (ypow is only valid mod u^self.prec).
        if n <= 0:
            raise ValueError(f"precision n must be positive, got {n}")
        if n > self.prec:
            raise ValueError(
                f"requested precision n={n} exceeds Weierstrass table precision {self.prec}"
            )
        RX, mu = self.RX, self.mu
        if len(rows_y) > len(self.ypow):
            raise ValueError(
                f"rows_y length {len(rows_y)} exceeds ypow table length {len(self.ypow)}"
            )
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
        """Return the generator y in A_c = L[[u]][y]/(W), safely handling mu == 1."""
        K, RX = self.K, self.RX
        if self.mu > 1:
            c = [RX([]) for _ in range(self.mu)]
            c[1] = RX([K(1)])
        else:
            # Defect 2 fix: for mu == 1, W(y) = y + w_0(u) so y = -w_0(u) mod W.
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
                    prod[i + j] = prod[i + j] + self.tr(ai * self.tr(bj, vp), vp)
        # Defensive valuation-aware precision bound when reducing k >= mu via ypow (valid mod u^self.prec).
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
                    c[i] = c[i] + self.tr(pk * yp[i], eff_vp)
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
            sc = s.coeffs()
            assert sc and not sc[0].is_zero()
            i0 = K(1) / sc[0]
            out = [i0] + [K(0)] * (m - 1)
            for k in range(1, m):
                acc = K(0)
                for i in range(1, min(k + 1, len(sc))):
                    acc = acc + sc[i] * out[k - i]
                out[k] = -i0 * acc
            return RX(out)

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
        y_el = self.norm((pole_bound, Y, vpv))
        x = self.shift(y_el, a - b)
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
                arr[idx * d_ext : idx * d_ext + len(lst)] = lst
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


# ============================================================================
# Hardened helpers for Defects 3, 4, 5 (also applied via p4_alg_hardening.patch)
# ============================================================================

def centre_identity_key(h: Any, centre_rec: dict) -> tuple[str, str, int, int, str]:
    """Immutable identity key for a singular centre (Defect 3 fix)."""
    return (
        json.dumps(h, sort_keys=True),
        str(centre_rec["kind"]),
        int(centre_rec["mu"]),
        int(centre_rec["d_res"]),
        json.dumps(centre_rec["psi"], sort_keys=True)
        if isinstance(centre_rec["psi"], (list, dict))
        else str(centre_rec["psi"]),
    )


def retry_stage2_centre(
    h: Any,
    target_key: tuple[str, str, int, int, str],
    init_prec: int,
    wid: int,
    enumerate_fn: Callable[[Any, int], tuple[Any, Any, list[dict]]],
    eval_fn: Callable[[Any, Any, dict, int], dict],
    max_attempts: int = 3,
    initial_state: tuple[Any, Any, list[dict]] | None = None,
) -> tuple[dict, int, tuple[Any, Any, list[dict]]]:
    """Defect 3 fix: rebuilds rows on PrecisionExhausted, re-matches target_key, raises on exhaustion."""
    prec = int(init_prec)
    state = initial_state
    last_exc: Exception | None = None
    for attempt in range(max_attempts):
        if state is None:
            state = enumerate_fn(h, prec)
        F, data, cs = state
        matches = [c for c in cs if centre_identity_key(h, c) == target_key]
        if len(matches) != 1:
            raise RuntimeError(
                f"Expected unique centre for key {target_key} at prec={prec}, found {len(matches)}"
            )
        try:
            rec = eval_fn(F, data, matches[0], prec)
            return rec, prec, state
        except (PrecisionExhausted, PrecisionError) as exc:
            last_exc = exc
            if attempt + 1 >= max_attempts or prec >= wid:
                break
            prec = min(wid, prec * 2)
            state = None  # Force full place & centre rebuild at increased precision
    raise PrecisionExhausted(
        f"Stage 2 exhausted after {max_attempts} attempts for {target_key} (max prec={prec}): {last_exc}"
    )


def load_validated_partial(part_path: Path, expected_inputs_sha256: dict[str, str]) -> dict[str, dict]:
    """Defect 3 fix: load partial Stage 2 results keyed by centre identity after digest verification."""
    if not part_path.exists():
        return {}
    raw = json.loads(part_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or "inputs_sha256" not in raw or "records" not in raw:
        raise ValueError(f"Unvalidated legacy partial file {part_path}: missing inputs_sha256/records envelope")
    if raw["inputs_sha256"] != expected_inputs_sha256:
        raise ValueError(f"Partial checkpoint {part_path} input digests do not match current inputs")
    by_key: dict[str, dict] = {}
    for rec in raw["records"]:
        k = rec.get("centre_key")
        if not k:
            raise ValueError(f"Partial checkpoint record missing centre_key: {rec}")
        by_key[str(k)] = rec
    return by_key


def save_validated_partial(part_path: Path, inputs_sha256: dict[str, str], records: list[dict]) -> None:
    payload = {"inputs_sha256": inputs_sha256, "records": records}
    part_path.write_text(json.dumps(payload, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")


def semantic_cert_payload(cert: dict) -> dict:
    """Return stable semantic subset of a P4-06 certificate, excluding volatile script_sha256."""
    return {k: v for k, v in cert.items() if k != "script_sha256"}


def canonical_json_sha256(obj: Any) -> str:
    serialized = json.dumps(obj, indent=1, sort_keys=True) + "\n"
    return hashlib.sha256(serialized.encode("utf-8")).hexdigest()


def verify_or_write_certificate(
    cert: dict,
    cert_path: Path,
    *,
    write_cert: bool = False,
    expected_manifest_path: Path | None = None,
) -> dict:
    """Defect 4 fix: read-only by default; verifies stable semantic subset (excluding script_sha256).

    In read-only mode (`write_cert=False`), failing to supply or find any pin manifest or existing
    certificate raises `RuntimeError` (hard failure) so verification can never silently pass empty.
    """
    serialized = json.dumps(cert, indent=1, sort_keys=True) + "\n"
    computed_sha = hashlib.sha256(serialized.encode("utf-8")).hexdigest()
    sem_payload = semantic_cert_payload(cert)
    semantic_sha = canonical_json_sha256(sem_payload)
    result: dict[str, Any] = {
        "computed_sha256": computed_sha,
        "semantic_sha256": semantic_sha,
        "wrote_certificate": False,
        "manifest_verified": False,
    }
    default_manifest = cert_path.parent / "p4_06_pinned_manifest.json"
    if expected_manifest_path is not None:
        pin: Path | None = expected_manifest_path
    elif not write_cert:
        if default_manifest.exists():
            pin = default_manifest
        elif cert_path.exists():
            pin = cert_path
        else:
            pin = None
    else:
        pin = None

    if pin is None and not write_cert:
        raise RuntimeError(
            "No pinned manifest or existing certificate available for read-only verification; "
            "pass expected_manifest_path or write_cert=True"
        )

    if pin is not None:
        if not pin.exists():
            raise FileNotFoundError(f"Pinned manifest not found: {pin}")
        pin_data = json.loads(pin.read_text(encoding="utf-8"))
        result["manifest_path"] = str(pin)
        if isinstance(pin_data, dict) and pin_data.get("schema") == "p4_06_semantic_manifest_v1":
            for fld in ("task", "prime", "inputs_sha256", "artifact_sha256", "totals"):
                if fld in pin_data and fld in cert and pin_data[fld] != cert[fld]:
                    raise AssertionError(
                        f"Semantic manifest field mismatch for '{fld}' against {pin}"
                    )
            expected_sem = pin_data["semantic_payload_sha256"]
            result["manifest_semantic_sha256"] = expected_sem
            if expected_sem != semantic_sha:
                raise AssertionError(
                    f"Semantic payload digest mismatch against manifest {pin}: "
                    f"computed={semantic_sha} != expected={expected_sem}"
                )
        else:
            pin_sem_sha = canonical_json_sha256(semantic_cert_payload(pin_data))
            result["manifest_semantic_sha256"] = pin_sem_sha
            if pin_sem_sha != semantic_sha:
                raise AssertionError(
                    f"Semantic certificate mismatch against pinned {pin}: "
                    f"computed={semantic_sha} != expected={pin_sem_sha}"
                )
        result["manifest_verified"] = True

    if write_cert:
        cert_path.write_text(serialized, encoding="utf-8", newline="\n")
        result["wrote_certificate"] = True
    return result


def extract_branches_hardened(
    rows,
    F,
    mu: int,
    target_s_prec: int,
    u_prec: int | None = None,
    *,
    extend_fn=None,
    lower_hull_fn=None,
    taylor_y_fn=None,
):
    """Defect 5 fix: Duval-Puiseux extraction with explicit precision propagation (no hardcoded +60 cliff)."""
    _extend = extend if extend_fn is None else extend_fn
    _lower_hull = lower_hull if lower_hull_fn is None else lower_hull_fn
    _taylor_y = taylor_y if taylor_y_fn is None else taylor_y_fn
    if mu < 1:
        raise ValueError(f"mu must be >= 1, got {mu}")
    if target_s_prec < 1:
        raise ValueError(f"target_s_prec must be >= 1, got {target_s_prec}")
    if u_prec is not None and u_prec < target_s_prec and mu == 1:
        raise PrecisionExhausted(f"u_prec={u_prec} < target_s_prec={target_s_prec} at smooth leaf")

    if mu == 1:
        RX, K = F.RX, F.K
        y_s = RX([])
        cur_p = 1
        while cur_p < target_s_prec:
            next_p = min(target_s_prec, 2 * cur_p)
            s_mod = RX([K(0)] * next_p + [K(1)])
            j_lim = min(len(rows) - 1, next_p)
            val, dval = RX([]), RX([])
            for j in range(j_lim, -1, -1):
                rj = RX(rows[j].coeffs()[:next_p])
                if j > 0:
                    dval = (dval * y_s + j * rj) % s_mod
                val = (val * y_s + rj) % s_mod
            dc = dval.coeffs()
            if not dc or dc[0].is_zero():
                raise PrecisionExhausted("non-unit derivative in smooth Newton lift")
            inv0 = K(1) / dc[0]
            inv_d = [inv0] + [K(0)] * (next_p - 1)
            for mk in range(1, next_p):
                acc = K(0)
                for is_k in range(1, min(mk + 1, len(dc))):
                    acc = acc + dc[is_k] * inv_d[mk - is_k]
                inv_d[mk] = -inv0 * acc
            y_s = (y_s - val * RX(inv_d)) % s_mod
            cur_p = next_p
        return [{"F": F, "q_tot": 1, "u_s": RX([K(0), K(1)]), "y_s": y_s, "emb": lambda x: x}]

    pts = [(j, ordx(rows[j])) for j in range(mu + 1) if ordx(rows[j]) is not None]
    if not pts or pts[0][0] != 0 or pts[-1] != (mu, 0):
        raise PrecisionExhausted("Newton polygon incomplete at current u-precision")
    hull = _lower_hull(pts)
    out = []
    jmax = len(rows) - 1
    for (j0, v0), (j1, v1) in zip(hull, hull[1:]):
        w, dv = j1 - j0, v0 - v1
        g_e = gcd(w, dv)
        q, h = w // g_e, dv // g_e
        M = q * v0 + h * j0
        if u_prec is not None:
            new_u_prec = q * u_prec - M
            if new_u_prec < target_s_prec:
                raise PrecisionExhausted(
                    f"Puiseux step precision exhausted: q*u_prec - M = {new_u_prec} < target_s_prec={target_s_prec}"
                )
        else:
            new_u_prec = None
        edge_poly = F.RX(
            [
                rows[j0 + k * q][v0 - k * h]
                if (j0 + k * q <= jmax and v0 - k * h <= rows[j0 + k * q].degree())
                else F.K(0)
                for k in range(g_e + 1)
            ]
        )
        for psi, mpsi in edge_poly.factor()[1]:
            if psi.degree() == 1:
                xi = -psi[0] / psi[1]
                F2 = F
                emb_step = lambda x: x
                emb_p = lambda p_in: p_in
            else:
                F2, emb_step, emb_p, xi = _extend(F, psi)
            vv = 0
            while (1 + vv * h) % q:
                vv += 1
            uu = (1 + vv * h) // q
            xv, xu, zero = xi ** vv, xi ** uu, F2.K(0)
            # No hardcoded `+ 60` truncation cap: keep all available exact terms up to new_u_prec
            # (or all polynomial terms when u_prec is None / exact).
            new_rows = []
            for j in range(jmax + 1):
                cs = emb_p(rows[j]).coeffs()
                out_c = []
                pw = F2.K(1)
                for i, c in enumerate(cs):
                    if not c.is_zero():
                        ee = q * i + h * j - M
                        if ee >= 0 and (new_u_prec is None or ee < new_u_prec):
                            if len(out_c) <= ee:
                                out_c.extend([zero] * (ee + 1 - len(out_c)))
                            out_c[ee] = c * pw
                    pw = pw * xv
                new_rows.append(F2.RX(out_c))
            while len(new_rows) - 1 > mpsi and new_rows[-1].is_zero():
                new_rows.pop()
            sub_branches = extract_branches_hardened(
                _taylor_y(new_rows, xu),
                F2,
                mpsi,
                target_s_prec,
                u_prec=new_u_prec,
                extend_fn=_extend,
                lower_hull_fn=_lower_hull,
                taylor_y_fn=_taylor_y,
            )
            for sb in sub_branches:
                F_L = sb["F"]
                RX_L, K_L = F_L.RX, F_L.K
                s_mod = RX_L([K_L(0)] * target_s_prec + [K_L(1)])
                xv_L, xu_L = sb["emb"](xv), sb["emb"](xu)

                def pm(p_s, ee):
                    rp = RX_L([K_L(1)])
                    bp = p_s
                    while ee > 0:
                        if ee & 1:
                            rp = (rp * bp) % s_mod
                        bp = (bp * bp) % s_mod
                        ee >>= 1
                    return rp

                out.append(
                    {
                        "F": F_L,
                        "q_tot": q * sb["q_tot"],
                        "u_s": (pm(sb["u_s"], q) * xv_L) % s_mod,
                        "y_s": (pm(sb["u_s"], h) * (RX_L([xu_L]) + sb["y_s"])) % s_mod,
                        "emb": (lambda es, est: lambda z: es(est(z)))(sb["emb"], emb_step),
                    }
                )
    return out


def strict_branch_orders(
    C: Centre,
    el,
    E_sh,
    mu: int,
    s_prec: int | None = None,
    *,
    require_nonneg: bool = True,
    extract_branches_fn=None,
    eval_on_br_fn=None,
) -> list[dict]:
    """Defect 5 fix: carry certified lower bound `avail - ps*q` through unresolved numerators.

    If `val` vanishes to available branch precision `avail = min(s_prec, vp * q)`:
      - We only know `ord(el) >= avail - ps * q`.
      - When `require_nonneg=True` and `avail < ps * q`, raise `PrecisionExhausted`
        rather than returning `None` that callers could misinterpret as nonnegative!
    """
    if extract_branches_fn is None or eval_on_br_fn is None:
        from p4_branches import eval_on_br as _eval_on_br
        extract_branches_fn = extract_branches_fn or extract_branches_hardened
        eval_on_br_fn = eval_on_br_fn or _eval_on_br
    ps, c, vp = el
    s_prec = int(s_prec or 24)
    out = []
    for br in extract_branches_fn(E_sh, C.F, mu, s_prec):
        val = eval_on_br_fn([C.RX(ci.coeffs()[:vp]) for ci in c], br, s_prec)
        q = int(br["q_tot"])
        avail = min(s_prec, vp * q)
        v = ordx(val)
        if v is None or v >= avail:
            lb = avail - ps * q
            if require_nonneg and lb < 0:
                raise PrecisionExhausted(
                    f"Unresolved branch numerator (avail={avail}) cannot certify nonnegative order "
                    f"against denominator pole ps*q={ps * q} (lower bound {lb} < 0)"
                )
            out.append({"order": None, "exact": False, "lower_bound": lb, "avail": avail, "ps_q": ps * q})
        else:
            exact_ord = v - ps * q
            out.append({"order": exact_ord, "exact": True, "lower_bound": exact_ord, "avail": avail, "ps_q": ps * q})
    return out


def strict_branch_values(
    C_rows,
    F2,
    mu: int,
    num_rows,
    den_rows_list,
    s_prec: int = 24,
    *,
    extract_branches_fn=None,
    eval_on_br_fn=None,
):
    """Defect 5 fix for branch_values: reject unresolved denominator or insufficient numerator precision."""
    if extract_branches_fn is None or eval_on_br_fn is None:
        from p4_branches import eval_on_br as _eval_on_br
        extract_branches_fn = extract_branches_fn or extract_branches_hardened
        eval_on_br_fn = eval_on_br_fn or _eval_on_br
    out = []
    for br in extract_branches_fn(C_rows, F2, mu, s_prec):
        FL = br["F"]
        n = eval_on_br_fn(num_rows, br, s_prec)
        d = None
        for dr in den_rows_list:
            e = eval_on_br_fn(dr, br, s_prec)
            d = e if d is None else d * e
        vn, vd = ordx(n), ordx(d)
        if vd is None or vd >= s_prec:
            raise PrecisionExhausted(f"Denominator order unresolved at s_prec={s_prec}")
        if vn is None or vn >= s_prec:
            lb = s_prec - vd
            if lb <= 0:
                raise PrecisionExhausted(
                    f"Numerator unresolved at s_prec={s_prec} with vd={vd}: cannot certify value/order"
                )
            out.append((br, FL, FL.K(0), lb))
            continue
        out.append((br, FL, (n[vd] / d[vd]) if vn == vd else (FL.K(0) if vn > vd else None), vn - vd))
    return out
