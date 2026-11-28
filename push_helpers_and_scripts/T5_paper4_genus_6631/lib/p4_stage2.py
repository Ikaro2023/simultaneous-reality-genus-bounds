"""Stage 2: centred-valuation generators at the centres left open by the base algebra.

For a valuation v centred at the centre, the residue of t (resp. t/b) is the value of
t-bar at the branch through which v's centre on T passes; hence a generator is admitted
only if its lemma applies to the reduced configuration on EVERY branch of the centre.

Rules (F-bar = (z-R)F_* reduced at the residue point; n = simple root at a pole, non-integral
jet by (L3); r = regular simple root, integral jet by (L1); xi1, xi2 = the two F_* roots of a cluster):
 RA  R^3 + r + r' (R regular) -> vartheta_R.  A cross pairing would force integral jets on both
     cluster roots, impossible by the triple-cluster identity (p4_cluster3: extreme terms -20, -62
     nonzero; Res = 317520 unit).  So {xi1, xi2} pair; unequal depths give v(h(xi1)) != v(h(xi2));
     hence v(xi1 - R) = v(xi2 - R) and vartheta_R is integral.
 RB  c^2 (c in {0, 25, inf}) + R^1 + r + r'  ->  vartheta_c  (Lemma 3.3(a), gamma in {-1/2, -1}).
 RD  R^3 + n + r,   RE  c^2 + n + R^1 + r  (n at a pole other than c).  r must pair with a cluster
     root, whose jet is then integral; the leading form (q2, resp. q_gamma) has nonzero extreme
     coefficients, forcing equal depth d with ratio sigma != -1.  In the translated coordinate
     (reversed polynomial for c = inf), G = lambda * prod(w - rho_i) has v(g0) = V + 2d,
     v(g1) = V + d, v(g2) = V (V = v(lambda n')), so g1^2/(g0 g2) and g0/g1 are integral;
     (g0/g1)*vartheta_c is integral only if n' is a unit and is omitted otherwise.
Every generator is also checked to have no pole on any special branch (consistency check).
"""
import sys, json
sys.dont_write_bytecode = True
from flint import fq_default_poly_ctx
from p4_places import *
from p4_gens import f_elements, translate, vartheta
from p4_inspect import reduced_quintic, branch_values, branch_orders


def config(KL, q, r0):
    """multiset of root tags of the reduced quintic: list of (tag, mult, degree)."""
    RX = fq_default_poly_ctx(KL)
    cs = list(q)
    while len(cs) > 1 and cs[-1].is_zero():
        cs = cs[:-1]
    if all(c.is_zero() for c in cs):
        return None
    Fp = RX(cs)
    tags = []
    if Fp.degree() < 5:
        tags.append(("inf", 5 - Fp.degree(), 1))
    PQ = RX([KL(625), KL(0), KL(14), KL(0), KL(1)])
    for fac, m in Fp.factor()[1]:
        if fac.degree() == 1:
            x = -fac[0] / fac[1]
            tg = "0" if x.is_zero() else "25" if x == KL(25) else "PQ" if PQ(x).is_zero() else ("R" if (r0 is not None and x == r0) else "reg")
            tags.append((tg, m, 1))
        else:
            tags.append(("PQ" if fac.gcd(PQ).degree() > 0 else "reg", m, fac.degree()))
    return sorted(tags)


def nreg_simple(tags):
    return sum(d for tg, m, d in tags if tg == "reg" and m == 1)


def rule_for(tags, binf, r_at_inf):
    """Return (rule, c) for an applicable rule or None.  c in {'R','0','25','inf'}."""
    if tags is None:
        return None
    total = sum(m * d for _, m, d in tags)
    assert total == 5
    poles = ("0", "25", "inf")
    reg1 = [(tg, m, d) for tg, m, d in tags if tg == "reg" and m == 1]
    others = [(tg, m, d) for tg, m, d in tags if not (tg == "reg" and m == 1)]
    nreg = sum(d for _, _, d in reg1)
    # RA: R^3 + two regular simple roots
    if others == [("R", 3, 1)] and nreg == 2:
        return ("RA", "R", None)
    # RD: R^3 + one simple pole-adjacent root + one regular simple root
    if nreg == 1 and len(others) == 2 and ("R", 3, 1) in others:
        n = [x for x in others if x != ("R", 3, 1)][0]
        if n[0] in poles and n[1] == 1:
            return ("RD", "R", n[0])
    # RB / RE: exact double root at a pole c (two F_* roots), R simple regular
    for c in poles:
        if (c, 2, 1) in others and ("R", 1, 1) in others:
            rest = [x for x in others if x not in ((c, 2, 1), ("R", 1, 1))]
            if rest == [] and nreg == 2:
                return ("RB", c, None)
            if len(rest) == 1 and rest[0][0] in poles and rest[0][0] != c and rest[0][1] == 1 and nreg == 1:
                return ("RE", c, rest[0][0])
    return None


def cluster_generators(C, f, tau, rule, c, c_el, kp, ntag=None):
    """Generators proved integral by the rule (see module docstring)."""
    if c == "inf":
        g = [f[4], f[3], f[2], f[1], f[0]]
        tc = tau
    else:
        g, tc = translate(C, f, tau, c_el)
    th = vartheta(C, g, tc, kp + 8)
    if rule in ("RA", "RB"):
        return {"vartheta_" + c: th}
    w = C.div(g[0], g[1], kp + 8)
    GA = C.div(C.mul(g[1], g[1]), C.mul(g[0], g[2]), kp + 8)
    out = {"g1^2/(g0 g2)@" + c: GA, "g0/g1@" + c: w}
    # w*vartheta_c is integral only if the non-integral root n stays finite in the
    # translated coordinate (n' = n - c, resp. 1/n for c = inf, must be a unit).
    n_large = (c == "inf" and ntag == "0") or (c != "inf" and ntag == "inf")
    if not n_large:
        out["(g0/g1)*vartheta_" + c] = C.mul(w, th)
    return out


def stage2_centre(F, data, c, d0c, prec):
    F2 = c["F2"]
    K = F2.K
    kp = 2 * d0c + 2
    cp = min(prec, 6 * d0c + 4 * c["mu"] + 80)
    C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
    te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
    binf = c["kind"] == "binf"
    tv = branch_values(E_sh, F2, c["mu"], Nt_sh, [Eb_sh, [d0]], 4 * kp)
    confs = []
    rules = set()
    for br, FL, val, o in tv:
        assert val is not None and o >= 0, "t-bar (t/b-bar) has a pole on a branch: integrality violated"
        KL = FL.K
        r0 = None if c["r0"] is None else br["emb"](c["r0"])
        b0 = None if binf else br["emb"](c["beta"])
        q = reduced_quintic(KL, r0, b0, val, binf=binf)
        tg = config(KL, q, r0)
        confs.append(tg)
        rules.add(rule_for(tg, binf, None))
    rec = {"configs": sorted(set(" ".join(f"{a}^{m}" + (f"(d{d})" if d > 1 else "") for a, m, d in tg) if tg else "degenerate" for tg in confs))}
    base = span_gain(C, [te, se], d0c, kp)
    rec["base_gain"] = base
    if len(rules) != 1 or None in rules:
        rec["rule"] = None
        rec["gain"] = base
        return rec
    rule, cc, ntag = rules.pop()
    f = f_elements(C, c["r0"], c["beta"], te, binf)
    cel = C.add(C.const(c["r0"]), C.u_pow(1)) if cc == "R" else (None if cc == "inf" else C.const(K(int(cc))))
    gens = cluster_generators(C, f, se, rule, cc, cel, kp, ntag)
    rec["branch_orders"] = {}
    for nm, g in gens.items():
        bo = branch_orders(C, g, E_sh, c["mu"], 4 * kp)
        assert all(o is None or o >= 0 for o in bo), f"{nm} has a pole on a special branch {bo}"
        rec["branch_orders"][nm] = bo
    rec["rule"] = rule + ":" + ",".join(gens)
    rec["gain"] = span_gain(C, [te, se] + list(gens.values()), d0c, kp)
    return rec


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else "base_sweep.json"
    sweep = json.load(open(src))
    import os
    part = "stage2.partial.json" if src == "base_sweep.json" else "stage2.preview.partial.json"
    out = json.load(open(part)) if os.path.exists(part) else []
    done = len(out)
    idx = 0
    for pl in sweep:
        h, m = pl["h"], pl["m_disc"]
        gaps = [r for r in pl["centres"] if r["base_gain_per_point"] < r["delta_per_point"]]
        if not gaps or h is None:
            continue
        prec = min(WID, m + 260)
        F, data, cs = enumerate_centres(h, prec)
        assert len(cs) == len(pl["centres"])
        for c, r in zip(cs, pl["centres"]):
            assert (c["kind"], c["mu"], c["d_res"]) == (r["kind"], r["mu"], r["d_res"])
            if r["base_gain_per_point"] >= r["delta_per_point"]:
                continue
            idx += 1
            if idx <= done:
                continue
            for attempt in range(3):
                try:
                    rec = stage2_centre(F, data, c, r["delta_per_point"], prec)
                    break
                except PrecisionExhausted:
                    prec = min(WID, prec * 2)
            rec.update({"h": h, "kind": r["kind"], "mu": r["mu"], "delta_per_point": r["delta_per_point"],
                        "geom_points": r["geom_points"], "base_gain_check": r["base_gain_per_point"]})
            assert rec["base_gain"] == r["base_gain_per_point"]
            print(h[:2], rec["kind"], rec["mu"], rec["delta_per_point"], rec["base_gain"], "->", rec["gain"], rec["rule"], rec["configs"], flush=True)
            out.append(rec)
            json.dump(out, open(part, "w"))
    json.dump(out, open("stage2.json" if src == "base_sweep.json" else "stage2.preview.json", "w"), indent=1, sort_keys=True)


if __name__ == "__main__":
    main()
