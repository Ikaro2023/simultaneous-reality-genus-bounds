#!/usr/bin/env python3
"""
test_new_curves.py -- certify THREE new singular plane curves with compute_exact_genus.py
=======================================================================================

For each curve we require 100 % agreement of

   (A)  g_A  = (d-1)(d-2)/2 - sum_P delta_P      (local conductors, ALL points of P^2 incl. infinity)
   (B)  g_RH = 1 + (n(=d) * (-2) + R)/2          (exact Newton-Puiseux Riemann-Hurwitz, generic model)
   (C)  an INDEPENDENT hand/closed-form derivation that does not use compute_exact_genus.py:
          C1: explicit rational parametrisation  (genus 0)
          C2: cyclic-cover Riemann-Hurwitz for the superelliptic normalisation y^3 = x^4 (x-1)^2 (x+1)
          C3: direct SymPy verification of 'ordinary quadruple point + ordinary cusp' and
              singular-locus completeness (lex Groebner elimination + squarefree infinity form,
              delta = 6 + 1 = 7, p_a = 15, g = 8) + Castelnuovo-Severi (non-hyperelliptic)

Then it writes NEW_CURVES_CERT.json (including the archived 5-invocation Lean checker receipt of DVRConductorNoGoingUp).
Run:  python test_new_curves.py
"""
import hashlib
import json
import os
import sys
from fractions import Fraction

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from compute_exact_genus import genus_report, total_degree, x, y  # noqa: E402

t = sp.symbols("t")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


def summarize(rep):
    loc = [
        {"point": l["point"], "delta": int(l["delta"]), "multiplicity_sequence": [int(m) for m in l["mult_seq"]]}
        for l in rep["route_A"]["local"]
    ]
    return {
        "degree": rep["degree"],
        "arithmetic_genus": (rep["degree"] - 1) * (rep["degree"] - 2) // 2,
        "local_conductors": loc,
        "sum_delta": int(rep["route_A"]["sum_delta"]),
        "genus_A_local_conductor_sum": int(rep["genus_A"]),
        "genus_B_riemann_hurwitz": int(rep["genus_RH"]),
        "abs_irreducible": bool(rep["abs_irreducible"]),
        "irreducibility_certificate": rep["irreducibility_certificate"],
        "internal_all_agree": bool(rep["all_agree"]),
    }


# --------------------------------------------------------------------------------------------
# Curve 1:  (y - x^2)^2 = x^5      ramphoid cusp (A_4, delta = 2) at the origin, + infinity
# --------------------------------------------------------------------------------------------
def curve1():
    f = sp.expand((y - x**2) ** 2 - x**5)
    rep = genus_report(f, (1, 2), "C1")
    out = summarize(rep)
    # independent: rational parametrisation x = t^2, y = t^4 + t^5 with inverse t = (y - x^2)/x^2
    par_ok = sp.expand(f.subs({x: t**2, y: t**4 + t**5}, simultaneous=True)) == 0
    # (y - x^2)/x^2 = t^5/t^4 = t
    inv2_ok = sp.simplify(((t**4 + t**5) - (t**2) ** 2) / (t**2) ** 2 - t) == 0
    out["independent_check"] = {
        "method": "rational parametrisation x=t^2, y=t^4+t^5 (birational, inverse t=(y-x^2)/x^2)",
        "parametrisation_satisfies_f": bool(par_ok),
        "inverse_rational": bool(inv2_ok),
        "genus": 0,
        "hand_deltas": {"[0:0:1]": 2, "[0:1:0]": 4},
    }
    ds = sorted(l["delta"] for l in out["local_conductors"])
    out["expected_deltas"] = [2, 4]
    out["agree_with_independent"] = bool(
        par_ok and inv2_ok and ds == [2, 4] and out["genus_A_local_conductor_sum"] == 0
        and out["genus_B_riemann_hurwitz"] == 0
    )
    out["equation"] = "(y - x^2)^2 - x^5"
    return out


# --------------------------------------------------------------------------------------------
# Curve 2:  y^3 = x^4 (x-1)^2 (x+1)   superelliptic, three different singularity types
# --------------------------------------------------------------------------------------------
def curve2():
    f = sp.expand(y**3 - x**4 * (x - 1) ** 2 * (x + 1))
    rep = genus_report(f, (-1, 0), "C2")
    out = summarize(rep)
    # independent: normalisation w = y/x gives w^3 = x (x-1)^2 (x+1): cyclic cover of P^1 of degree 3
    n = 3
    exps = {0: 1, 1: 2, -1: 1}
    exp_inf = -sum(exps.values())  # degree 4 -> exponent at infinity = -4
    branch = [pt for pt, e in exps.items() if e % n] + ([("inf")] if exp_inf % n else [])
    r = len(branch)
    # every branch point has gcd(n, exponent) = 1  -> totally ramified (e = 3)
    total_ram = all(sp.gcd(n, e) == 1 for e in list(exps.values()) + [exp_inf] if e % n)
    g_cover = sp.Rational(-2 * n + r * (n - 1), 2) + 1
    out["independent_check"] = {
        "method": "normalisation w=y/x, w^3 = x(x-1)^2(x+1): cyclic 3-cover of P^1 totally ramified at "
                  "0, 1, -1, inf  =>  2g-2 = -2*3 + 4*2",
        "branch_points": [str(b) for b in branch],
        "all_totally_ramified": bool(total_ram),
        "genus": int(g_cover),
        "hand_deltas": {"[0:0:1] (y^3=x^4, E6)": 3, "[1:0:1] (y^3=u^2, A2)": 1, "[0:1:0] (z^4 = x^7)": 9},
        "hand_arithmetic_genus": 15,
        "hand_genus_via_deltas": 15 - (3 + 1 + 9),
    }
    ds = sorted(l["delta"] for l in out["local_conductors"])
    out["expected_deltas"] = [1, 3, 9]
    out["agree_with_independent"] = bool(
        total_ram and int(g_cover) == 2 and ds == [1, 3, 9]
        and out["genus_A_local_conductor_sum"] == 2 and out["genus_B_riemann_hurwitz"] == 2
    )
    out["equation"] = "y^3 - x^4 (x-1)^2 (x+1)"
    return out


# --------------------------------------------------------------------------------------------
# Curve 3:  degree 7, ordinary QUADRUPLE point at the origin + ordinary CUSP at (1,0)
# --------------------------------------------------------------------------------------------
C3_F = (
    "3*x**7 - 6*x**6 + 2*x**5*y**2 - 5*x**5*y + 3*x**5 - x**4*y**2 + 4*x**4*y - 3*x**3*y**3 + x**3*y**2 "
    "+ x**3*y + 3*x**2*y**5 + 3*x**2*y**4 + x**2*y**3 + x**2*y**2 + 3*x*y**5 - 2*x*y**4 - 2*x*y**3 "
    "- 3*y**7 + 3*y**6 - 70*y**5"
)


def curve3():
    f = sp.expand(sp.sympify(C3_F, locals={"x": x, "y": y}))
    rep = genus_report(f, (2, 1), "C3")
    out = summarize(rep)
    # independent direct verification (sympy Taylor expansions, no library code)
    P = sp.Poly(f, x, y)
    # (i) origin: lowest-degree homogeneous part has degree 4 and equals x y (x-y)(x+2y) -> ordinary 4-fold point
    low = sum(c * x**i * y**j for (i, j), c in P.terms() if i + j == 4)
    below = [(i, j) for (i, j), c in P.terms() if i + j < 4]
    ordinary4 = (not below) and sp.expand(low - x * y * (x - y) * (x + 2 * y)) == 0
    # (ii) cusp at (1,0): local coordinates x=1+u, y=u+v, f=g(u,v): g, g_u, g_v, g_uu, g_uv vanish; g_vv, g_uuu != 0
    u, v = sp.symbols("u v")
    g = sp.expand(f.subs({x: 1 + u, y: u + v}, simultaneous=True))
    D = lambda a, b: sp.diff(g, u, a, v, b).subs({u: 0, v: 0}) if (a or b) else g.subs({u: 0, v: 0})
    cusp = all(D(a, b) == 0 for (a, b) in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)]) and D(0, 2) != 0 and D(3, 0) != 0
    # (iii) independent completeness check (SymPy only, no library code):
    #   affine singular locus via lex Groebner elimination + specialized y-gcds;
    #   line at infinity Z=0 via squarefree degree-7 binary form and [0:1:0] off curve.
    fx, fy = sp.diff(f, x), sp.diff(f, y)
    gb = sp.groebner([f, fx, fy], y, x, order="lex", domain=sp.QQ)
    elim_x = sp.Poly(gb[-1], x, domain=sp.QQ).monic()
    g0 = sp.gcd(
        sp.gcd(sp.Poly(f.subs(x, 0), y, domain=sp.QQ), sp.Poly(fx.subs(x, 0), y, domain=sp.QQ)),
        sp.Poly(fy.subs(x, 0), y, domain=sp.QQ),
    ).monic()
    g1 = sp.gcd(
        sp.gcd(sp.Poly(f.subs(x, 1), y, domain=sp.QQ), sp.Poly(fx.subs(x, 1), y, domain=sp.QQ)),
        sp.Poly(fy.subs(x, 1), y, domain=sp.QQ),
    ).monic()
    hom7 = sum(c * y**j for (i, j), c in P.terms() if i + j == 7)
    lead7 = sp.Poly(hom7, y, domain=sp.QQ)
    inf_smooth = (
        lead7 == sp.Poly(3 + 2 * y**2 + 3 * y**5 - 3 * y**7, y, domain=sp.QQ)
        and sp.gcd(lead7, lead7.diff()).degree() == 0
        and P.coeff_monomial((0, 7)) == -3
    )
    complete_indep = (
        elim_x == sp.Poly(x**5 * (x - 1) ** 2, x, domain=sp.QQ)
        and g0 == sp.Poly(y**3, y, domain=sp.QQ)
        and g1 == sp.Poly(y, y, domain=sp.QQ)
        and inf_smooth
    )
    ds = sorted(l["delta"] for l in out["local_conductors"])
    # (iv) Castelnuovo-Severi: projection from the quadruple point is a g^1_3; a g^1_2 and a g^1_3 on a genus-g
    # curve (coprime degrees, so no common factorisation) force g <= (2-1)(3-1) = 2 < 8  =>  NOT hyperelliptic.
    out["independent_check"] = {
        "method": "direct Taylor expansion + independent SymPy completeness check: ordinary quadruple point "
                  "(tangent cone x*y*(x-y)*(x+2y)) at [0:0:1], ordinary cusp at [1:0:1], lex Groebner "
                  "elimination x^5*(x-1)^2 with specialized y-gcds y^3, y, and squarefree degree-7 form "
                  "at infinity; delta = 4*3/2 + 1 = 7; g = 15 - 7",
        "ordinary_quadruple_point_at_origin": bool(ordinary4),
        "ordinary_cusp_at_(1,0)": bool(cusp),
        "independent_completeness_verified": bool(complete_indep),
        "lex_elim_x": str(elim_x.as_expr()),
        "gcd_y_at_x0": str(g0.as_expr()),
        "gcd_y_at_x1": str(g1.as_expr()),
        "infinity_smooth_verified": bool(inf_smooth),
        "hand_deltas": {"[0:0:1]": 6, "[1:0:1]": 1},
        "hand_genus": 15 - 7,
        "non_hyperelliptic_argument": "g^1_3 from projection at the quadruple point + Castelnuovo-Severi "
                                      "(g <= 2 if a g^1_2 existed) vs g = 8",
    }
    out["expected_deltas"] = [1, 6]
    out["agree_with_independent"] = bool(
        ordinary4 and cusp and complete_indep and ds == [1, 6]
        and out["genus_A_local_conductor_sum"] == 8 and out["genus_B_riemann_hurwitz"] == 8
    )
    out["equation"] = str(f)
    return out


# --------------------------------------------------------------------------------------------
def baseline():
    """Sanity & regression suite:
      - smooth cubic (g=1) and nodal cubic (g=0);
      - B1 regression: x^2 - y^5 = 0 (g=0, single nonzero partial on Z=0 at [1:0:0], delta=2+4);
      - projective-shift regression: (x - y)^2 - (2*x + y)^5 = 0 (g=0, infinity singularity at [1:-2:0]);
      - two-infinity-singularity quartic: x^2*y^2 - x^2 - y^2 - x*y + 1 = 0 (g=1, ordinary nodes at [1:0:0] and [0:1:0]).
    """
    res = {}
    cases = [
        ("y^2=x^3-x+1", sp.expand(y**2 - x**3 + x - 1), (1, 1), 1, []),
        ("y^2=x^2(x+1)", sp.expand(y**2 - x**2 * (x + 1)), (3, 6), 0, [1]),
        ("x^2=y^5 (B1 infinity regression)", sp.expand(x**2 - y**5), (1, 1), 0, [2, 4]),
        ("(x-y)^2=(2x+y)^5 (shifted infinity)", sp.expand((x - y) ** 2 - (2 * x + y) ** 5), (0, 1), 0, [2, 4]),
        ("x^2*y^2-x^2-y^2-x*y+1 (two inf nodes)", sp.expand(x**2 * y**2 - x**2 - y**2 - x * y + 1), (0, 1), 1, [1, 1]),
    ]
    for label, f_c, wit, g_exp, deltas_exp in cases:
        r = genus_report(f_c, wit, label)
        ds = sorted(int(l["delta"]) for l in r["route_A"]["local"])
        ok = bool(r["all_agree"] and r["genus_A"] == g_exp and r["genus_RH"] == g_exp and ds == deltas_exp)
        assert ok, f"Regression failed on {label}: gA={r['genus_A']}, gRH={r['genus_RH']}, ds={ds}"
        res[label] = {
            "A": int(r["genus_A"]),
            "RH": int(r["genus_RH"]),
            "expected": g_exp,
            "local_deltas": ds,
            "all_agree": bool(r["all_agree"]),
        }
    return res


def main():
    curves = {"C1_ramphoid_A4": curve1(), "C2_superelliptic_E6_A2_infty": curve2(), "C3_quadruple_point_plus_cusp": curve3()}
    base = baseline()
    base_ok = all(v["A"] == v["RH"] == v["expected"] and v["all_agree"] for v in base.values())
    all_ok = base_ok
    for name, c in curves.items():
        ok = (
            c["internal_all_agree"]
            and c["genus_A_local_conductor_sum"] == c["genus_B_riemann_hurwitz"]
            and c["agree_with_independent"]
            and c["arithmetic_genus"] - c["sum_delta"] == c["genus_A_local_conductor_sum"]
        )
        c["PASS"] = bool(ok)
        all_ok &= ok
        print(f"{name:34s} deg={c['degree']} sum_delta={c['sum_delta']} gA={c['genus_A_local_conductor_sum']} "
              f"gRH={c['genus_B_riemann_hurwitz']} independent={c['agree_with_independent']} PASS={ok}")
    print("baseline", base, "ok" if base_ok else "FAIL")

    # Lean receipt of the formal no-going-up / genus-squeeze theorem
    rec_path = next(
        (
            p for p in [
                os.path.join(HERE, "DVRConductorNoGoingUp_VERIFICATION.json"),
                os.path.join(HERE, "..", "receipts", "DVRConductorNoGoingUp_VERIFICATION.json"),
                os.path.join(HERE, "..", "..", "lean", "receipts", "DVRConductorNoGoingUp_VERIFICATION.json"),
            ]
            if os.path.exists(p)
        ),
        os.path.join(HERE, "..", "..", "lean", "receipts", "DVRConductorNoGoingUp_VERIFICATION.json"),
    )
    lean_path = next(
        (
            p for p in [
                os.path.join(HERE, "DVRConductorNoGoingUp.lean"),
                os.path.join(HERE, "..", "lean", "DVRConductorNoGoingUp.lean"),
                os.path.join(HERE, "..", "..", "lean", "DVRConductorNoGoingUp.lean"),
            ]
            if os.path.exists(p)
        ),
        os.path.join(HERE, "..", "..", "lean", "DVRConductorNoGoingUp.lean"),
    )
    receipt = {}
    if os.path.exists(rec_path):
        r = json.load(open(rec_path, encoding="utf-8"))
        receipt = {
            "module": r["module"],
            "all_five_passed": r["all_five_passed"],
            "kernels": ["lean.exe", "leanchecker.exe", "con-leche.exe --verified", "con-ron.exe --verified", "nanoda_bin.exe"],
            "source_sha256": r["source_sha256"],
            "olean_sha256": r["olean_sha256"],
            "export_sha256": r["export"]["sha256"],
            "targets": r["targets"],
            "lean_stdout_axioms": r["lean"]["stdout"],
            "con_leche": r["con_leche_verified"]["stdout"].strip(),
            "con_ron": r["con_ron_verified"]["stdout"].strip(),
            "nanoda": " ".join(r["nanoda_bin"]["stdout"].split()),
            "receipt_file": "DVRConductorNoGoingUp_VERIFICATION.json",
        }
    cert = {
        "title": "NEW_CURVES_CERT: three new singular plane curves, exact genus by two independent routes",
        "all_pass": bool(all_ok),
        "baseline_and_infinity_regressions": base,
        "curves": curves,
        "files_sha256": {
            "compute_exact_genus.py": sha(os.path.join(HERE, "compute_exact_genus.py")),
            "test_new_curves.py": sha(os.path.join(HERE, "test_new_curves.py")),
            "DVRConductorNoGoingUp.lean": sha(lean_path),
        },
        "lean_receipt_DVRConductorNoGoingUp": receipt,
        "honest_scope": [
            "Route A/B are exact rational computations; singular points, multiple tangent directions, and multiple Newton residual roots must be Q-rational (and irrational branch fibers in Route B must be simple, v(disc)=1); the code raises Unsupported otherwise.",
            "Absolute irreducibility is certified by Q-irreducibility + a smooth Q-point (not by a general algorithm).",
            "The Lean module certifies abstract algebraic integral descent (Liu Lemma 4.1.18) and conditional bidegree-(1156,269) genus-squeeze arithmetic (g_p = 6631); in Paper 4 the characteristic-zero bounds 6631 <= g(C) <= 16570 hold assuming Global Inputs (G1)-(G3), and the Lean module does NOT formalise the Python algorithm.",
        ],
    }
    with open(os.path.join(HERE, "NEW_CURVES_CERT.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cert, fh, indent=1, default=str)
        fh.write("\n")
    print("ALL_PASS =", all_ok, "-> NEW_CURVES_CERT.json written")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
