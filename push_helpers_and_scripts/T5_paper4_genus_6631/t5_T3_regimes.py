"""T5 Target 3: exact regime diagnosis over P(R)Q(R) = 0 (DIAGNOSTIC, credits nothing).

Notation.  Place X in {P, Q}, pi = X(R), e = v(pi) = v(R - rho) (rho the root of X in F_{p^2}),
s = b - t.  Exact decomposition (t5_T3_pq_lemma.py):  F = c0 + s c_s + t c_t.
 * at P = 0:  c0 = pi A0,  c_t = pi A_t,  c_s = pi A_s - kappa W     -> dominant variable  vs = s
 * at Q = 0:  c0 = pi A0,  c_s = pi A_s,  c_t = pi A_t - kappa W     -> dominant variable  vs = t
 (W = P(z) Q(z) (25 - z); kappa(rho) a unit, certified in T3_pq_lemma_cert.json).
 Write o for the other variable (o = t at P = 0, o = s at Q = 0).

Regimes for a centred valuation v (finite b; t, s integral by Lemma PQ-base):
  (R0)  v(vs) = 0      :  F/vs  -> -kappa W.  F_* roots -> the four poles != rho (all L3-adjacent).
  (R1)  0 < v(vs) < e  :  excluded (t5_T3_pq_lemma REGIME_TABLE).
  (R2)  v(vs) = e      :  F/pi  -> A0 + obar A_o + lambda (A_vs - kappa W), lambda = (vs/pi)bar
                          (a one-parameter family; A_vs is O(pi) -> drops: F/pi -> A0 + obar A_o - lambda kappa W).
  (R3)  v(vs) > e      :  F/pi  -> A0 + obar A_o  =  X(z) (z - rho) q2(z; obar)   [proved below, exact]
At a centre the residue vsbar is fixed: vsbar != 0 forces (R0) for every valuation centred there;
vsbar = 0 allows exactly (R2) and (R3).  This script certifies the factorisation in (R3), computes
the residues tbar, sbar at every one of the 58 centres from the exact element t = N/(D0 E_b) of A_c,
and classifies the centres; output certs/T3_regimes.json.
"""
import sys, json, os, hashlib, gc
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
import sympy as sp
from p4_places import *
from p4_alg import PrecisionExhausted
from p4_inspect import branch_values

BASE = str(Path(__file__).resolve().parent)
OUT = os.path.join(BASE, "certs", "T3_regimes.json")
GAIN = os.path.join(BASE, "certs", "T3_pq_base_gain.json")
PLACES = {"P=0": [25, 6, 1], "Q=0": [25, P - 6, 1]}

z, R, o, rho = sp.symbols("z R o rho")
Pz = z**2 + 6 * z + 25
Qz = z**2 - 6 * z + 25
PR, QR = Pz.subs(z, R), Qz.subs(z, R)
W = Pz * Qz * (25 - z)
c0 = PR * QR * (R * W + (R - 25) * z * Pz * Qz)
cs = (R - 25) * QR * (PR * z * sp.diff(Pz, z) * Qz * (25 - z) - R * sp.diff(PR, R) * W)
ct = (R - 25) * PR * (QR * z * Pz * sp.diff(Qz, z) * (25 - z) - R * sp.diff(QR, R) * W)


def reduce_rho(expr, minpoly):
    """expr polynomial in (z, o, rho) -> remainder mod minpoly(rho)."""
    pe = sp.Poly(sp.expand(expr), rho)
    return sp.expand(sp.rem(pe.as_expr(), minpoly, rho))


def symbolic():
    out = {}
    for name, pi, Xz, c_o in (("P=0", PR, Pz, ct), ("Q=0", QR, Qz, cs)):
        minp = sp.expand(Xz.subs(z, rho))
        A0 = sp.cancel(c0 / pi)
        Ao = sp.cancel(c_o / pi)
        assert sp.denom(A0) == 1 and sp.denom(Ao) == 1
        red = reduce_rho((A0 + o * Ao).subs(R, rho), minp)           # (R3) reduction F/pi
        # divide by X(z) (z - rho) over Q(rho)
        divisor = sp.expand(Xz * (z - rho))
        qq, rr = sp.div(sp.Poly(red, z), sp.Poly(divisor, z))
        rem = reduce_rho(rr.as_expr(), minp)
        # reduce the quotient coefficients mod minpoly; the remainder must vanish mod minpoly
        assert sp.expand(rem) == 0, (name, rem)
        q2 = sp.Poly(qq.as_expr(), z)
        assert q2.degree() == 2
        coeffs = [reduce_rho(cf, minp) for cf in q2.all_coeffs()]
        # re-check exactly: red - X(z)(z - rho) q2 == 0 mod minpoly
        chk = reduce_rho(red - divisor * sum(cf * z**(2 - i) for i, cf in enumerate(coeffs)), minp)
        assert chk == 0
        out[name] = {"R3_reduction": "F/pi -> X(z) (z - rho) q2(z; o)",
                     "q2_coeffs_z2_z1_z0 (mod minpoly(rho))": [str(sp.factor(cf)) for cf in coeffs],
                     "minpoly": str(minp)}
        out[name]["_coeffs"] = coeffs
    return out


def to_K(expr, K, rho_val, o_val):
    """evaluate a polynomial in (rho, o) with rational coefficients in the field K."""
    pe = sp.Poly(sp.expand(expr), rho, o)
    acc = K(0)
    for (i, j), cf in pe.terms():
        cf = sp.Rational(cf)
        acc = acc + K(int(cf.p) % P) / K(int(cf.q) % P) * rho_val**i * o_val**j
    return acc


def residue(el):
    ps, c, vp = el
    assert ps == 0, "element not integral at the centre"
    c0_ = c[0]
    return c0_[0] if not c0_.is_zero() else None


def classify_root(x, K, rho_val):
    PQ = lambda y: (y * y + K(6) * y + K(25)) * (y * y - K(6) * y + K(25))
    if x.is_zero():
        return "0"
    if x == K(25):
        return "25"
    if x == rho_val:
        return "rho"
    if PQ(x).is_zero():
        return "PQroot"
    return "reg"


def centres_table(sym):
    gains = json.load(open(GAIN))["centres"] if os.path.exists(GAIN) else {}
    rows = []
    for name, h in PLACES.items():
        F, data, cs_ = enumerate_centres(h, WID)
        coeffs = sym[name]["_coeffs"]
        for c in cs_:
            F2 = c["F2"]
            tr = lambda r: F2.RX(c["emb_p"](r).coeffs()[:WID])
            rows_ = taylor_y([tr(r) for r in data[0]], c["beta"]) if c["kind"] == "fin" else [tr(r) for r in data[0][::-1]]
            d0c, br, D = centre_delta(F2, rows_, c["mu"], WID)
            key = f"{name}|{c['kind']}|{c['psi']}|mu{c['mu']}|d{d0c}"
            g = gains.get(key)
            cp = 140
            bprec = 80
            for _ in range(5):
                try:
                    C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
                    tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], bprec)
                    if any(o is None or o < 0 or val is None for _, _, val, o in tv):
                        raise PrecisionExhausted("branch_values unresolved")
                    break
                except PrecisionExhausted:
                    cp = min(cp * 2, 1600)
                    bprec = min(bprec * 2, 1200)
            else:
                raise RuntimeError("precision " + key)
            del C, E_sh, Eb_sh, Nt_sh, Ns_sh
            gc.collect()
            rec = {"key": key, "kind": c["kind"], "mu": c["mu"], "delta_per_point": d0c,
                   "geom_points": F.deg * c["d_res"], "num_branches": len(tv)}
            if g is not None:
                rec["certified_gain_per_point"] = g["gain_per_point"]
                rec["open_per_point"] = d0c - g["gain_per_point"]
            branch_recs = []
            regime_tags = set()
            r3_roots_set = set()
            for br_i, FL, tb, o_val in tv:
                KL = FL.K
                rho_val = br_i["emb"](c["r0"])
                if c["kind"] == "binf":
                    vsb = (KL(1) - tb) if name == "P=0" else tb
                    tag = "b=inf, v(vs) = v(b) < 0 (vs/b unit)" if not vsb.is_zero() else "b=inf, v(vs) > v(b)"
                    regime_tags.add(tag)
                    branch_recs.append({"tbar": str(tb), "(vs/b)bar": str(vsb), "regime": tag})
                else:
                    beta = br_i["emb"](c["beta"])
                    sb = beta - tb
                    vsb = sb if name == "P=0" else tb
                    ob = tb if name == "P=0" else sb
                    if not vsb.is_zero():
                        tag = "R0: v(vs) = 0"
                        regime_tags.add(tag)
                        branch_recs.append({
                            "tbar": str(tb), "sbar": str(sb), "vs_bar": str(vsb), "regime": tag,
                            "R0_pairing_constraint": {"sbar == -1": sb == KL(-1), "tbar == sbar == -1": (tb == KL(-1) and sb == KL(-1)), "tbar == 0": tb.is_zero()}
                        })
                    else:
                        tag = "R2/R3: vs_bar = 0"
                        regime_tags.add(tag)
                        q2 = [to_K(cf.subs(o, sp.Symbol("o")), KL, rho_val, ob) for cf in coeffs]
                        RX = FL.RX
                        qp = RX([q2[2], q2[1], q2[0]])
                        roots = []
                        if qp.degree() == 2:
                            for fac, m in qp.factor()[1]:
                                if fac.degree() == 1:
                                    roots.append(f"{classify_root(-fac[0] / fac[1], KL, rho_val)}^{m}")
                                else:
                                    roots.append(f"deg{fac.degree()}^{m}")
                        else:
                            roots.append(f"q2 degenerate (degree {qp.degree()}): a root -> z = inf")
                        r3_str = "rho^2 (R + xi)  rhobar^1  " + "  ".join(sorted(roots))
                        r3_roots_set.add(r3_str)
                        branch_recs.append({"tbar": str(tb), "sbar": str(sb), "vs_bar": "0", "regime": tag, "R3_reduced_roots": r3_str})
            rec["regimes"] = sorted(regime_tags)
            if r3_roots_set:
                rec["R3_reduced_roots"] = sorted(r3_roots_set)
            rec["distinct_tbar_count"] = len({b["tbar"] for b in branch_recs})
            rec["branch_sample"] = branch_recs[:6]
            rows.append(rec)
    return rows


def main():
    sym = symbolic()
    rows = centres_table(sym)
    summ = {}
    for r in rows:
        k = " + ".join(x.split(":")[0] for x in r["regimes"])
        s = summ.setdefault(k, {"centres": 0, "delta": 0, "certified": 0})
        s["centres"] += 1
        s["delta"] += r["delta_per_point"] * r["geom_points"]
        s["certified"] += r.get("certified_gain_per_point", 0) * r["geom_points"]
    for v in sym.values():
        v.pop("_coeffs")
    cert = {"task": "T5/Target3 regime diagnosis over PQ = 0 (no units credited)", "symbolic": sym,
            "centres": rows, "summary_by_regime_class": summ,
            "script_sha256": hashlib.sha256(open(__file__, "rb").read()).hexdigest()}
    json.dump(cert, open(OUT, "w"), indent=1, sort_keys=True)
    print(json.dumps({k: v for k, v in cert.items() if k != "centres"}, indent=1))
    for r in rows:
        print(r["key"], r["regimes"], "distinct_tbar=", r["distinct_tbar_count"],
              r.get("certified_gain_per_point"), "/", r["delta_per_point"])


if __name__ == "__main__":
    main()
