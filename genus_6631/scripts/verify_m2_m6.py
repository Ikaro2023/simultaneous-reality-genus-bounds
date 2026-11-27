#!/usr/bin/env python3
"""Portable, deterministic, asserting verification of Lemma 3.1 (ell_bar factorization)
and Proposition 3.4 (M_2 affine nodes, 58 exceptional nodes across 6 Frobenius orbits,
and M_6 ordinary triple points), using shipped release data (including the shipped frozen
E_p archive companion_tables/cm_curve_E_mod_1000003.json.gz).

Writes deterministic JSON (no wall-clock timings) to ../certs/m2_m6_cert.json so
re-execution preserves exact SHA-256 checksums.
"""
import json
import random
import sys
import time
from math import comb
from pathlib import Path

import numpy as np
from flint import fq_default_ctx, fq_default_poly_ctx, nmod_poly

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from ref_common import P, load_rows

DATA_DIR = HERE.parent / "data"
COMP_DIR = HERE.parent.parent / "companion_tables"
OUT_JSON = HERE.parent / "certs" / "m2_m6_cert.json"

inv = lambda a: pow(a % P, -1, P)

FOURTEEN_CLASSES = [
    ("R", [0, 1]),
    ("R+1", [1, 1]),
    ("R-5", [P - 5, 1]),
    ("R+5", [5, 1]),
    ("R-25", [P - 25, 1]),
    ("R^2+25", [25, 0, 1]),
    ("P(R)", [25, 6, 1]),
    ("Q(R)", [25, P - 6, 1]),
    ("R^2+8R-25", [P - 25, 8, 1]),
    ("R^2-8R-25", [P - 25, P - 8, 1]),
    ("R-214011", [P - 214011, 1]),
    ("R-119326", [P - 119326, 1]),
    ("R^2+245963", [245963, 0, 1]),
    ("R^2+434030", [434030, 0, 1]),
]


def interp(xs, ys):
    res = nmod_poly([0], P)
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        num = nmod_poly([1], P)
        den = 1
        for j, xj in enumerate(xs):
            if j != i:
                num = num * nmod_poly([(-xj) % P, 1], P)
                den = den * (xi - xj) % P
        res = res + num * (yi * inv(den) % P)
    return res


def verify_ell_bar_first_principles():
    """Recompute ell_bar(R) = [t^41] Sigma_hat_1(R, 0, t) (mod p) directly from the
    definitions of F, N, D, and verify exact degree 234 supported solely on the 14 classes.
    """
    zc = lambda *a: nmod_poly([int(c) % P for c in a], P)
    z = zc(0, 1)
    Pz, Qz, m25 = zc(25, 6, 1), zc(25, -6, 1), zc(25, -1)
    Om = z * Pz * Qz * m25
    Om0 = Pz * Qz * m25
    Om25 = z * Pz * Qz
    Om1 = Om.derivative()
    Om2 = Om1.derivative()
    A_ = Pz * Qz * m25
    B_ = z * Pz.derivative() * Qz * m25
    C_ = z * Pz * Qz.derivative() * m25
    Dz = z * Pz * Qz
    XS = [0, 1, 2, 3, 4]
    TS = list(range(3, 39))

    def ell_at(R0):
        PR = (R0 * R0 + 6 * R0 + 25) % P
        QR = (R0 * R0 - 6 * R0 + 25) % P
        kR = (R0 - 25) * PR * QR % P
        rr = [[] for _ in range(5)]
        zs, ds = [], []
        for t in TS:
            kal = (
                R0 * PR * QR
                + t * R0 * (2 * R0 + 6) * (R0 - 25) * QR
                - t * R0 * (2 * R0 - 6) * (R0 - 25) * PR
            ) % P
            F = kal * A_ + (kR * (-t % P) % P) * B_ + (kR * t % P) * C_ + kR * Dz
            Fs, rem = divmod(F, nmod_poly([(-R0) % P, 1], P))
            assert rem.is_zero()
            d = F.derivative()
            F2 = d.derivative()
            F3 = F2.derivative()
            JF = F2 * Om - 2 * d * Om1
            KF = F3 * Om * Om - 3 * F2 * Om * Om1 + 3 * d * (2 * Om1 * Om1 - Om * Om2)
            Dn = 24 * Om * d * d * d
            Nn = (
                (P - 3) * (3 * Om0 * Om0 - 4 * Om0 * Om25 + 8 * Om25 * Om25) * d * d
                + 6 * (2 * Om25 - Om0) * JF * d
                + 3 * KF * d
                - 5 * JF * JF
            )
            pol = interp(XS, [int(Fs.resultant(X * Dn - Nn)) for X in XS])
            for i in range(5):
                rr[i].append(int(pol[i]))
            zs.append(int(Fs[4]))
            ds.append(int(Fs.resultant(Fs.derivative())) * inv(int(Fs[4])) % P)
        r = [interp(TS, rr[i]) for i in range(5)]
        zeta = interp(TS, zs)
        disc = interp(TS, ds)
        e = []
        for i in range(5):
            q, rem = divmod(r[i], zeta * zeta)
            assert rem.is_zero()
            e.append(q)
        Z = 4 * e[4] * e[2] - e[3] * e[3]
        num = 8 * e[4] * e[4] * e[1] - e[3] * Z
        tt = nmod_poly([0, 1], P)
        Lp = disc * tt * (-tt)
        q, rem = divmod(num, Lp ** 5)
        assert rem.is_zero() and q.degree() <= 41
        return int(q[41]) if q.degree() >= 41 else 0

    rng = random.Random(11)
    pts = rng.sample(range(30, P), 262)
    vals = {r0: ell_at(r0) for r0 in pts}
    ell_poly = interp(pts[:240], [vals[r0] for r0 in pts[:240]])
    assert ell_poly.degree() == 234
    assert all(int(ell_poly(r0)) == vals[r0] for r0 in pts[240:])

    rem = ell_poly
    exponents = {}
    for name, coeffs in FOURTEEN_CLASSES:
        c = nmod_poly(coeffs, P)
        fac = c.factor()[1]
        assert len(fac) == 1 and fac[0][1] == 1, f"{name} not irreducible mod p"
        m = 0
        while True:
            qq, rr = divmod(rem, c)
            if rr.is_zero():
                rem = qq
                m += 1
            else:
                break
        exponents[name] = m
    assert rem.degree() == 0 and not rem.is_zero(), f"Unexpected cofactor deg {rem.degree()}"
    expected_exp = [3, 8, 6, 6, 57, 9, 9, 9, 17, 17, 8, 8, 4, 4]
    assert [exponents[nm] for nm, _ in FOURTEEN_CLASSES] == expected_exp
    return ell_poly, {
        "degree": ell_poly.degree(),
        "interpolation_points": 240,
        "holdout_points_verified": 22,
        "fourteen_class_exponents": exponents,
        "residual_cofactor_degree": 0,
        "exact_support_equals_fourteen_classes": True,
    }


def verify_m2_and_58_nodes(Erow, Ntrow, Nsrow, D0p, D, ell_poly):
    M2 = nmod_poly([int(x) for x in np.load(COMP_DIR / "m2_aff.npy")], P)
    sec = nmod_poly([int(x) for x in np.load(COMP_DIR / "alpha_m2.npy")], P)
    assert M2.degree() == 250035
    assert M2.gcd(M2.derivative()).degree() == 0
    q, rem = divmod(D, M2 * M2)
    assert rem.is_zero() and q.gcd(M2).degree() == 0
    assert ell_poly.gcd(M2).degree() == 0

    def horner(polys, k_lo=0, fac=lambda j: 1, der=0):
        val = nmod_poly([0], P)
        for j in range(len(polys) - 1, k_lo - 1, -1):
            c = polys[j]
            for _ in range(der):
                c = c.derivative()
            val = (val * sec + (fac(j) * c) % M2) % M2
        return val

    assert horner(Erow).is_zero()
    assert horner(Erow, der=1).is_zero()
    assert horner(Erow, 1, lambda j: j).is_zero()
    ERR = horner(Erow, der=2)
    ERb = horner(Erow, 1, lambda j: j, der=1)
    Ebb = horner(Erow, 2, lambda j: j * (j - 1) % P)
    hess = (ERR * Ebb - ERb * ERb) % M2
    assert hess.gcd(M2).degree() == 0 and Ebb.gcd(M2).degree() == 0

    assert horner(Ntrow).is_zero()
    NR = horner(Ntrow, der=1)
    Nb = horner(Ntrow, 1, lambda j: j)
    Wt = (Ebb * NR - ERb * Nb) % M2
    g58 = Wt.gcd(M2)
    assert g58.degree() == 58
    gt58 = nmod_poly([int(x) for x in np.load(DATA_DIR / "gt58.npy")], P)
    g58_monic = g58 * inv(int(g58[g58.degree()]))
    gt58_monic = gt58 * inv(int(gt58[gt58.degree()]))
    assert g58_monic == gt58_monic

    # Certify all 58 exceptional nodes across their 6 Frobenius orbits
    L = 5
    zc = lambda *a: nmod_poly([int(c) % P for c in a], P)
    z_, Pz, Qz, m25 = zc(0, 1), zc(25, 6, 1), zc(25, -6, 1), zc(25, -1)
    A_ = [int(c) for c in (Pz * Qz * m25).coeffs()]
    B_ = [int(c) for c in (z_ * Pz.derivative() * Qz * m25).coeffs()]
    C_ = [int(c) for c in (z_ * Pz * Qz.derivative() * m25).coeffs()]
    Dz = [int(c) for c in (z_ * Pz * Qz).coeffs()]

    orbit_records = []
    tot_nodes = 0
    for phi, mult in sorted(g58.factor()[1], key=lambda fm: (fm[0].degree(), int(fm[0][0]))):
        assert mult == 1
        d = phi.degree()
        K = fq_default_ctx(P, 2 * d)
        RX = fq_default_poly_ctx(K)
        zero, one = K(0), K(1)
        R0 = RX([K(int(c)) for c in phi.coeffs()]).roots()[0][0]
        phi5 = phi ** L

        def ev(poly, x):
            acc = zero
            for c in reversed([int(c) for c in poly.coeffs()]):
                acc = acc * x + K(c)
            return acc

        def taylor(poly):
            r = poly % phi5
            cs = [int(c) for c in r.coeffs()]
            acc = [zero] * L
            for c in reversed(cs):
                new = [zero] * L
                for k in range(L):
                    new[k] = acc[k] * R0 + (acc[k - 1] if k else zero)
                new[0] = new[0] + K(c)
                acc = new
            return acc

        b0 = ev(sec % phi, R0)
        b0pow = [one]
        for _ in range(270):
            b0pow.append(b0pow[-1] * b0)

        def bivar(polys, maxord):
            T = [taylor(q) for q in polys]
            out = {}
            for i in range(maxord + 1):
                for j in range(maxord + 1 - i):
                    acc = zero
                    for jj in range(j, len(polys)):
                        acc = acc + K(comb(jj, j) % P) * T[jj][i] * b0pow[jj - j]
                    out[(i, j)] = acc
            return out

        E_loc = bivar(Erow, 4)
        NT_loc = bivar(Ntrow, 3)
        NS_loc = bivar(Nsrow, 3)
        assert E_loc[(0, 0)].is_zero() and E_loc[(1, 0)].is_zero() and E_loc[(0, 1)].is_zero()
        assert NT_loc[(0, 0)].is_zero() and NS_loc[(0, 0)].is_zero()
        quad = RX([E_loc[(2, 0)], E_loc[(1, 1)], E_loc[(0, 2)]])
        ms = [r for r, _ in quad.roots()]
        assert len(ms) == 2

        def smul(a, b, n=L):
            out = [zero] * n
            for i, x in enumerate(a[:n]):
                if x.is_zero():
                    continue
                for j, y in enumerate(b[: n - i]):
                    out[i + j] = out[i + j] + x * y
            return out

        def sadd(a, b, n=L):
            return [(a[i] if i < len(a) else zero) + (b[i] if i < len(b) else zero) for i in range(n)]

        def sscale(a, c):
            return [x * c for x in a]

        def sub_series(C, beta, db=0, maxord=4):
            res = [zero] * L
            bp = [[one] + [zero] * (L - 1)]
            for _ in range(maxord + 1):
                bp.append(smul(bp[-1], beta))
            for (i, j), c in C.items():
                if j < db or c.is_zero():
                    continue
                coef = c * K(j % P) if db == 1 else c
                term = [zero] * i + sscale(bp[j - db], coef)
                res = sadd(res, term[:L])
            return res

        def sdiv(a, b, n):
            o = next(k for k, x in enumerate(b) if not x.is_zero())
            assert all(a[k].is_zero() for k in range(o))
            a2, b2 = a[o:], b[o:]
            inv0 = one / b2[0]
            q_out = []
            for k in range(n):
                acc = a2[k] if k < len(a2) else zero
                for i in range(1, k + 1):
                    if i < len(b2):
                        acc = acc - b2[i] * q_out[k - i]
                q_out.append(acc * inv0)
            return q_out

        D0s = taylor(D0p)
        Rs = [R0, one] + [zero] * (L - 2)
        const = lambda v: [K(v % P)] + [zero] * (L - 1)
        get = lambda lst, k: K(lst[k]) if k < len(lst) else zero
        branches = []
        for m in ms:
            beta = [zero, m, zero, zero, zero]
            lin = E_loc[(1, 1)] + K(2) * E_loc[(0, 2)] * m
            assert not lin.is_zero()
            for order in (3, 4):
                s = sub_series(E_loc, beta)
                beta[order - 1] = -s[order] / lin
            assert all(x.is_zero() for x in sub_series(E_loc, beta))
            Eb = sub_series(E_loc, beta, db=1)
            den = smul(D0s, Eb)
            t = sdiv(sub_series(NT_loc, beta, maxord=3), den, 3) + [zero] * (L - 3)
            tau = sdiv(sub_series(NS_loc, beta, maxord=3), den, 3) + [zero] * (L - 3)
            bs = sadd([b0] + [zero] * (L - 1), beta)
            R2 = smul(Rs, Rs)
            PR = sadd(sadd(R2, sscale(Rs, K(6))), const(25))
            QR = sadd(sadd(R2, sscale(Rs, K(P - 6))), const(25))
            Rm25 = sadd(Rs, const(-25))
            kR = smul(smul(Rm25, PR), QR)
            bmt = sadd(bs, sscale(t, K(P - 1)))
            dPR = sadd(sscale(Rs, K(2)), const(6))
            dQR = sadd(sscale(Rs, K(2)), const(-6))
            kal = sadd(
                sadd(
                    smul(smul(Rs, PR), QR),
                    sscale(smul(smul(smul(smul(bmt, Rs), dPR), Rm25), QR), K(P - 1)),
                ),
                sscale(smul(smul(smul(smul(t, Rs), dQR), Rm25), PR), K(P - 1)),
            )
            kb = smul(kR, bmt)
            kt = smul(kR, t)
            F = [
                sadd(
                    sadd(sscale(kal, get(A_, k)), sscale(kb, get(B_, k))),
                    sadd(sscale(kt, get(C_, k)), sscale(kR, get(Dz, k))),
                )
                for k in range(6)
            ]
            G = [None] * 5
            rem_f = F[5]
            G[4] = rem_f
            for k in range(4, 0, -1):
                rem_f = sadd(F[k], smul(rem_f, Rs))
                G[k - 1] = rem_f
            assert all(x.is_zero() for x in sadd(F[0], smul(rem_f, Rs))[:3])
            f0, f1, f2, f3, zt = G
            fer = sadd(
                sadd(smul(smul(tau, tau), tau), sscale(smul(smul(f2, tau), tau), K(P - 1))),
                sadd(
                    smul(sadd(smul(f1, f3), sscale(smul(zt, f0), K(P - 4))), tau),
                    sscale(
                        sadd(
                            sadd(smul(smul(f0, f3), f3), sscale(smul(smul(zt, f0), f2), K(P - 4))),
                            smul(smul(zt, f1), f1),
                        ),
                        K(P - 1),
                    ),
                ),
            )
            assert all(x.is_zero() for x in fer[:3])
            num_th = sadd(sadd(smul(tau, tau), sscale(smul(f2, tau), K(P - 1))), smul(f3, f1))
            theta0 = sdiv(num_th, smul(zt, f0), 1)[0]
            branches.append(dict(f0=f0, f1=f1, f2=f2, f3=f3, zt=zt, t0=t[0], theta0=theta0))

        ba, bb = branches
        assert ba["t0"] == bb["t0"] and not ba["f2"][0].is_zero()
        if ba["f0"][0].is_zero() and ba["f1"][0].is_zero():
            kind, lo, mid = "z=0", "f0", "f1"
            reg_q = RX([ba["f2"][0], ba["f3"][0], ba["zt"][0]])
        else:
            assert ba["zt"][0].is_zero() and ba["f3"][0].is_zero()
            kind, lo, mid = "z=inf", "zt", "f3"
            reg_q = RX([ba["f0"][0], ba["f1"][0], ba["f2"][0]])
        # R2-9: explicitly assert residual quadratic has two simple regular roots away from poles and R0
        assert reg_q.degree() == 2 and reg_q.gcd(reg_q.derivative()).degree() == 0
        for bad_poly in (
            RX([zero, one]),
            RX([K(P - 25), one]),
            RX([-R0, one]),
            RX([K(25), K(6), one]),
            RX([K(25), K(P - 6), one]),
        ):
            assert reg_q.gcd(bad_poly).degree() == 0, f"Residual regular quadratic hits pole/R0 on deg {d}"
        first_nz = lambda s: next(k for k, x in enumerate(s[:3]) if not x.is_zero())
        ords = (first_nz(ba[lo]), first_nz(bb[lo]))
        assert sorted(ords) == [1, 2]
        b_ord1, b_ord2 = (ba, bb) if ords[0] == 1 else (bb, ba)
        assert b_ord2[mid][1] * b_ord2[mid][1] == K(24) * b_ord2[lo][2] * b_ord2["f2"][0]
        diff = b_ord2["theta0"] - b_ord1["theta0"]
        dl = [int(c) for c in diff.to_list()]
        assert dl[0] == 24 and all(c == 0 for c in dl[1:])
        tot_nodes += d
        orbit_records.append({
            "degree": d,
            "pole_cluster": kind,
            "regular_quadratic_separable_and_pole_free": True,
            "theta_diff": 24,
            "f11_sq_eq_24_f02_f20": True,
        })

    assert tot_nodes == 58
    z0_degs = sorted(r["degree"] for r in orbit_records if r["pole_cluster"] == "z=0")
    zinf_degs = sorted(r["degree"] for r in orbit_records if r["pole_cluster"] == "z=inf")
    assert z0_degs == [1, 2, 26] and zinf_degs == [2, 2, 25]
    return {
        "deg_M2": 250035,
        "M2_squarefree": True,
        "M2_sq_exact_divides_Disc": True,
        "gcd_ell_bar_M2_deg": 0,
        "hessian_and_Ebb_units_mod_M2": True,
        "nodes_separated_by_t_directly": 249977,
        "exceptional_nodes_count": 58,
        "matches_gt58_npy": True,
        "exceptional_orbits_z0": z0_degs,
        "exceptional_orbits_zinf": zinf_degs,
        "exceptional_orbits_detail": orbit_records,
        "delta_units_M2": 250035,
    }


def verify_m6(Erow, Nsrow, D0p, D, ell_poly):
    places = json.loads((COMP_DIR / "places.json").read_text(encoding="utf-8"))
    m6_places = [pl for pl in places if pl.get("m") == 6]
    assert len(m6_places) == 5
    fact = [1, 1, 2, 6]

    def hasse(poly, i):
        q = poly
        for _ in range(i):
            q = q.derivative()
        return q * inv(fact[i])

    place_records = []
    tot_m6 = 0
    for pl in m6_places:
        h = nmod_poly(pl["h"], P)
        d = h.degree()
        fac = h.factor()[1]
        assert len(fac) == 1 and fac[0][1] == 1

        def kinv(a):
            g, s, _ = (a % h).xgcd(h)
            assert g.degree() == 0
            return (s * inv(int(g[0]))) % h

        # Exact multiplicity 6 in Disc and coprimality to ell_bar
        v = 0
        q = D
        while True:
            qq, rr = divmod(q, h)
            if rr.is_zero():
                q = qq
                v += 1
            else:
                break
        assert v == 6
        assert not (ell_poly % h).is_zero()

        # Euclid gcd(E, E_b) over K[b] -> (b - b0)^2
        f = [c % h for c in Erow]
        fp = [(j * f[j]) % h for j in range(1, 270)]

        def trim(a):
            while a and a[-1].is_zero():
                a.pop()
            return a

        def poly_rem(a, b):
            a = list(a)
            ib = kinv(b[-1])
            db = len(b) - 1
            while len(a) - 1 >= db and a:
                lead = (a[-1] * ib) % h
                sh = len(a) - 1 - db
                for k in range(db + 1):
                    a[sh + k] = (a[sh + k] - lead * b[k]) % h
                a = trim(a)
            return a

        A, B = trim(list(f)), trim(list(fp))
        while B:
            A, B = B, poly_rem(A, B)
        il = kinv(A[-1])
        G = [(c * il) % h for c in A]
        assert len(G) == 3
        b0 = (G[1] * inv(P - 2)) % h
        assert ((b0 * b0 - G[0]) % h).is_zero()

        b0pow = [nmod_poly([1], P)]
        for _ in range(269):
            b0pow.append((b0pow[-1] * b0) % h)

        def taylor(polys, i, j):
            acc = nmod_poly([0], P)
            for jj in range(j, len(polys)):
                acc = (acc + (comb(jj, j) % P) * ((hasse(polys[jj], i) % h) * b0pow[jj - j])) % h
            return acc

        E_t = {(i, j): taylor(Erow, i, j) for i in range(4) for j in range(4 - i)}
        assert all(E_t[(i, j)].is_zero() for i in range(3) for j in range(3 - i))
        c3 = [E_t[(3, 0)], E_t[(2, 1)], E_t[(1, 2)], E_t[(0, 3)]]
        assert not c3[3].is_zero()
        N_t = {(i, j): taylor(Nsrow, i, j) for i in range(3) for j in range(3 - i)}
        assert all(N_t[(i, j)].is_zero() for i in range(2) for j in range(2 - i))

        i3 = kinv(c3[3])
        Cm = [(c * i3) % h for c in c3[:3]]

        def mulC(a, b):
            prod = [nmod_poly([0], P) for _ in range(5)]
            for x_ in range(3):
                for y_ in range(3):
                    prod[x_ + y_] = (prod[x_ + y_] + a[x_] * b[y_]) % h
            for k in (4, 3):
                cf = prod[k]
                for t_ in range(3):
                    prod[k - 3 + t_] = (prod[k - 3 + t_] - cf * Cm[t_]) % h
            return prod[:3]

        basis = [
            [nmod_poly([1], P), nmod_poly([0], P), nmod_poly([0], P)],
            [nmod_poly([0], P), nmod_poly([1], P), nmod_poly([0], P)],
            [nmod_poly([0], P), nmod_poly([0], P), nmod_poly([1], P)],
        ]

        def hankel_disc(el):
            pw = [basis[0]]
            for _ in range(4):
                pw.append(mulC(pw[-1], el))
            s_ = [sum((mulC(x_, basis[k])[k] for k in range(3)), nmod_poly([0], P)) % h for x_ in pw]
            return (
                s_[0] * (s_[2] * s_[4] - s_[3] * s_[3])
                - s_[1] * (s_[1] * s_[4] - s_[3] * s_[2])
                + s_[2] * (s_[1] * s_[3] - s_[2] * s_[2])
            ) % h

        # Tangent cone separable
        assert not hankel_disc([nmod_poly([0], P), nmod_poly([1], P), nmod_poly([0], P)]).is_zero()

        # Invert dC/db in K[m]/(C)
        den = [E_t[(2, 1)], (2 * E_t[(1, 2)]) % h, (3 * E_t[(0, 3)]) % h]
        cols = [mulC(den, e) for e in basis]
        Mx = [[cols[c][r] for c in range(3)] + [nmod_poly([1 if r == 0 else 0], P)] for r in range(3)]
        for c in range(3):
            piv = next(r for r in range(c, 3) if not Mx[r][c].is_zero())
            Mx[c], Mx[piv] = Mx[piv], Mx[c]
            ip = kinv(Mx[c][c])
            Mx[c] = [(e * ip) % h for e in Mx[c]]
            for r in range(3):
                if r != c and not Mx[r][c].is_zero():
                    fct = Mx[r][c]
                    Mx[r] = [(Mx[r][k] - fct * Mx[c][k]) % h for k in range(4)]
        dinv = [Mx[r][3] for r in range(3)]
        numS = [N_t[(2, 0)], N_t[(1, 1)], N_t[(0, 2)]]
        iD0 = kinv(D0p % h)
        tau = [(c * iD0) % h for c in mulC(numS, dinv)]
        assert not hankel_disc(tau).is_zero()

        tot_m6 += d
        place_records.append({"degree": d, "v_disc": v, "ell_unit": True, "cone_separable": True, "tau_sigma_separates": True})

    assert tot_m6 == 1568
    assert sorted(r["degree"] for r in place_records) == [1, 9, 146, 526, 886]
    return {
        "num_closed_places": 5,
        "degrees": sorted(r["degree"] for r in place_records),
        "total_triple_points": 1568,
        "delta_units_M6": 4704,
        "places_detail": place_records,
    }


def main():
    t0 = time.time()
    rows = load_rows()
    Erow = [nmod_poly(r, P) for r in rows]
    Ntrow = [nmod_poly([int(x) for x in r], P) for r in np.load(DATA_DIR / "Nt_red.npy")]
    Nsrow = [nmod_poly([int(x) for x in r], P) for r in np.load(DATA_DIR / "Ns_red.npy")]
    D0p = nmod_poly([int(x) for x in np.load(DATA_DIR / "Dt_red.npy")], P)
    D = nmod_poly([int(x) for x in np.load(COMP_DIR / "disc.npy")], P)

    ell_poly, ell_cert = verify_ell_bar_first_principles()
    m2_cert = verify_m2_and_58_nodes(Erow, Ntrow, Nsrow, D0p, D, ell_poly)
    m6_cert = verify_m6(Erow, Nsrow, D0p, D, ell_poly)

    out = {
        "p": P,
        "ell_bar_first_principles": ell_cert,
        "M2_affine_nodes": m2_cert,
        "M6_ordinary_triple_points": m6_cert,
        "total_M2_M6_delta_units": m2_cert["delta_units_M2"] + m6_cert["delta_units_M6"],
        "all_passed": True,
    }
    assert out["total_M2_M6_delta_units"] == 254739
    with OUT_JSON.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(out, indent=2) + "\n")
    elapsed = round(time.time() - t0, 2)
    print(f"[ALL PASS] ell_bar (deg 234, 14 classes), M_2 (250035 incl. 58 nodes in 6 orbits), and M_6 (1568 -> 4704) verified in {elapsed}s!")


if __name__ == "__main__":
    main()
