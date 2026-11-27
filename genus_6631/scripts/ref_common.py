"""Shared helper module for loading the frozen E_p coefficients and performing
exact finite-field polynomial evaluation and interpolation over F_p.

By default loads companion_tables/cm_curve_E_mod_1000003.json.gz shipped in
this release (override optionally via REF_SRC or PAPER4_CURVE_ZIP).
"""
import gzip
import hashlib
import json
import os
import struct
import zipfile
from pathlib import Path

P = int(os.environ.get("REF_P", "1000003"))
SRC = os.environ.get("REF_SRC")
CURVE_ZIP = os.environ.get("PAPER4_CURVE_ZIP")
D_R = 1156
N_B = 269
MEMBER = "cm_curve_E_mod_1000003.json.gz"
SOURCE_SHA = "57ca947c1bc34d1b9af49116587a519fd7df2b7038fa516afc5a17062a6c2779"
PUBLISHED_DISC_SHA = "5f3ccbc6f6a951941a80cdb023b2d281bf4d2ad315b8639dd5fd463da532848a"
HERE = Path(__file__).resolve().parent
OUT = HERE.parent.parent / "companion_tables"


def load_rows():
    """rows[j][k] = coefficient of b^j R^k in E_p."""
    default_gz = OUT / MEMBER
    if SRC:
        blob = Path(SRC).read_bytes()
    elif CURVE_ZIP:
        with zipfile.ZipFile(Path(CURVE_ZIP)) as z:
            blob = z.read(MEMBER)
    elif default_gz.exists():
        blob = default_gz.read_bytes()
    else:
        raise FileNotFoundError(
            f"Missing {default_gz}; set REF_SRC to {MEMBER} or PAPER4_CURVE_ZIP to CM_IV_original.zip."
        )
    if P == 1_000_003:
        assert hashlib.sha256(blob).hexdigest() == SOURCE_SHA, "coefficient file hash mismatch"
    src = json.loads(gzip.decompress(blob))
    rows = src["b_coeffs_ascending_R"]
    assert src["prime"] == P and len(rows) == N_B + 1
    assert all(len(r) == D_R + 1 for r in rows)
    assert all(0 <= c < P for r in rows for c in r)
    return rows


def sha_u32(coeffs):
    h = hashlib.sha256()
    for c in coeffs:
        h.update(struct.pack("<I", int(c)))
    return h.hexdigest()


def interpolate_ap(ys, p=P):
    """Unique polynomial of degree < N with f(i) = ys[i], i = 0..N-1 (N < p).

    Lagrange form with factorial weights, summed by a product tree using only
    nmod_poly multiplication and addition.
    """
    from flint import nmod_poly
    n = len(ys)
    assert n < p
    fac = [1] * n
    for i in range(1, n):
        fac[i] = fac[i - 1] * i % p
    inv = [1] * n
    inv[n - 1] = pow(fac[n - 1], -1, p)
    for i in range(n - 1, 0, -1):
        inv[i - 1] = inv[i] * i % p
    # weight_i = (-1)^(n-1-i) / (i! (n-1-i)!)
    cs = [0] * n
    for i in range(n):
        y = int(ys[i])
        if y:
            w = y * inv[i] % p * inv[n - 1 - i] % p
            if (n - 1 - i) & 1:
                w = p - w
            cs[i] = w

    def rec(lo, hi):
        if hi - lo == 1:
            return nmod_poly([cs[lo]], p), nmod_poly([(p - lo) % p, 1], p)
        mid = (lo + hi) // 2
        pl, ql = rec(lo, mid)
        pr, qr = rec(mid, hi)
        return pl * qr + pr * ql, ql * qr

    import sys
    sys.setrecursionlimit(10000)
    num, _ = rec(0, n)
    return num
