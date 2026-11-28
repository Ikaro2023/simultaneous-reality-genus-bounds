"""Standalone READ-ONLY verifier for certs/T5_master_certificate.json.  Writes nothing.

  python -B verify_t5_master.py            # full: digests + invariants + symbolic replay
  python -B verify_t5_master.py --quick    # digests + invariants only

Checks
 1. SHA-256 of every script / sub-certificate equals the digest pinned in the master certificate,
    and every sub-certificate's own `script_sha256` equals the current digest of its producer.
 2. The master certificate is re-derived from the sub-certificates (t5_build_master.build, a pure
    function) and must be identical: per-centre capacity (credit <= P4-06 open units of the same
    (h, kind, mu, delta) signature), base gain == P4-06 proved_per_point, strata pairwise disjoint
    by place, open partition 4 + 1418 + 4856 = 6278, totals and genus bound.
 3. Symbolic replay (SymPy, F_p with p = 1,000,003) of Lemma L_pm, identities (M) m = 2, 3, 4,
    Lemmas C3, C4, C2, and Lemma PQ-base (decomposition, reductions, units, L3 coefficients),
    compared field-by-field with the stored certificates.
"""
import sys, os, json, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
BASE = str(Path(__file__).resolve().parent)
sys.path.insert(0, BASE)
sys.path.insert(0, os.path.join(BASE, "lib"))
import flint
flint.ctx.threads = 1

FAIL = []


def check(cond, msg):
    print(("  ok   " if cond else "  FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def sha(rel):
    return hashlib.sha256(open(os.path.join(BASE, rel), "rb").read()).hexdigest()


def load(rel):
    return json.load(open(os.path.join(BASE, rel)))


def norm(x):
    return json.loads(json.dumps(x, sort_keys=True))


def digests(m):
    print("[1] digests")
    for group in ("scripts", "subcertificates"):
        for rel, d in m["sha256"][group].items():
            check(d is not None and os.path.exists(os.path.join(BASE, rel)) and sha(rel) == d, f"{rel} sha256")
    producers = {"certs/T1_Lpm_cert.json": "t5_T1_Lpm.py", "certs/T2_cluster_lemmas_cert.json": "t5_T2_cluster_lemmas.py",
                 "certs/T2_lemma_C2_cert.json": "t5_T2_lemma_C2.py", "certs/T2_rules.json": "t5_T2_apply.py",
                 "certs/T2_rule_C2.json": "t5_T2_apply_C2.py", "certs/T3_pq_lemma_cert.json": "t5_T3_pq_lemma.py",
                 "certs/T3_pq_base_gain.json": "t5_T3_pq_base_gain.py", "certs/T3_regimes.json": "t5_T3_regimes.py"}
    for c, s in producers.items():
        check(load(c).get("script_sha256") == sha(s), f"{c} produced by current {s}")
    c2 = load("certs/T2_rule_C2.json")
    check(c2.get("routine_sha256") == sha("t5_T2_apply.py"), "T2_rule_C2.json used the current t5_T2_apply.run")


def invariants(m):
    print("[2] invariants / disjointness (re-derivation)")
    import t5_build_master as B
    m2 = norm(B.build())
    # the master pins the digest of itself-independent files only; compare everything
    check(m2 == norm(m), "master certificate re-derived identically from the sub-certificates")
    s = m["strata"]
    new = s["T1_Lpm"]["proved_new"] + s["T2_other122"]["proved_new"] + s["T3_PQ0"]["proved_new"]
    check(new == m["new_proved_total"], f"new units {new} = T1 + T2 + T3")
    check(m["proved_after"] == 296631 + new and m["open_after"] == 6278 - new, "proved/open after")
    check(m["genus_upper_after"] == 12909 - new, f"genus upper bound 12909 - {new} = {m['genus_upper_after']}")
    check(s["T1_Lpm"]["proved_new"] <= 4 and s["T2_other122"]["proved_new"] <= 1418 and s["T3_PQ0"]["proved_new"] <= 4856,
          "per-stratum credit <= P4-06 open units")


def symbolic():
    print("[3] symbolic replay")
    import t5_T1_Lpm as T1
    c1 = load("certs/T1_Lpm_cert.json")
    check(norm(T1.symbolic_checks()) == norm(c1["symbolic"]), "Lemma L_pm symbolic checks (G1 factorisation, units, exact identity)")
    import t5_T2_cluster_lemmas as T2
    c2 = load("certs/T2_cluster_lemmas_cert.json")
    check(norm(T2.cluster_identity(3)) == norm(c2["identity_m3"]), "identity (M), m = 3")
    check(norm(T2.cluster_identity(4)) == norm(c2["identity_m4"]), "identity (M), m = 4")
    check(norm(T2.lemma_C3()) == norm(c2["lemma_C3"]), "Lemma C3")
    check(norm(T2.lemma_C4()) == norm(c2["lemma_C4"]), "Lemma C4 (incl. Groebner certificates over GF(p))")
    import t5_T2_lemma_C2 as C2
    c3 = load("certs/T2_lemma_C2_cert.json")
    check(norm(C2.verify_identity_m2()) == norm(c3["identity_m2"]), "identity (M), m = 2")
    check(norm(C2.lemma_C2()) == norm(c3["lemma_C2"]), "Lemma C2")
    # Lemma PQ-base (re-implemented checks of t5_T3_pq_lemma.main, read-only)
    import sympy as sp
    from p4_lemmas import fstar_symbolic, z, R, b, t
    import t5_T3_pq_lemma as PQL
    F, f, phi1, alpha = fstar_symbolic()
    Pz = z**2 + 6 * z + 25; Qz = z**2 - 6 * z + 25
    PR = Pz.subs(z, R); QR = Qz.subs(z, R)
    W = Pz * Qz * (25 - z)
    c0 = PR * QR * (R * W + (R - 25) * z * Pz * Qz)
    cs = (R - 25) * QR * (PR * z * sp.diff(Pz, z) * Qz * (25 - z) - R * sp.diff(PR, R) * W)
    ct = (R - 25) * PR * (QR * z * Pz * sp.diff(Qz, z) * (25 - z) - R * sp.diff(QR, R) * W)
    check(sp.expand(F - (c0 + (b - t) * cs + t * ct)) == 0, "PQ-base: F = c0 + (b-t) c_s + t c_t exactly")
    cpq = load("certs/T3_pq_lemma_cert.json")
    for name, poly, other in (("P=0", PR, QR), ("Q=0", QR, PR)):
        rho = sp.solve(poly, R)[0]
        c0r, csr, ctr = (sp.expand(x.subs(R, rho)) for x in (c0, cs, ct))
        dom, kap = (csr, -(rho - 25) * QR.subs(R, rho) * rho * sp.diff(PR, R).subs(R, rho)) if name == "P=0" else \
                   (ctr, -(rho - 25) * PR.subs(R, rho) * rho * sp.diff(QR, R).subs(R, rho))
        check(c0r == 0 and (ctr == 0 if name == "P=0" else csr == 0) and sp.expand(dom - kap * W) == 0,
              f"PQ-base {name}: reduction to kappa W")
        ok, N = PQL.unit_in_Qi(kap)
        check(ok and N == cpq["places"][name]["units"]["kappa"]["norm"], f"PQ-base {name}: kappa unit, norm {N}")
        check(all(v["unit"] for v in cpq["places"][name]["units"].values()), f"PQ-base {name}: all pole separations units")
    g = sp.Symbol("g")
    check(int((6 * g**2 + 6 * g + 1).subs(g, 0)) == 1 and int((6 * g**2 + 6 * g + 1).subs(g, -1)) == 1, "L3 coefficients 1, 1")
    import t5_T3_regimes as RG
    sym = RG.symbolic()
    for v in sym.values():
        v.pop("_coeffs")
    check(norm(sym) == norm(load("certs/T3_regimes.json")["symbolic"]), "PQ regime (R3) factorisation X(z)(z-rho)q2")


def main():
    m = load("certs/T5_master_certificate.json")
    digests(m)
    invariants(m)
    if "--quick" not in sys.argv:
        symbolic()
    print()
    print(m["genus_bounds_before"], " ->  ", m["genus_bounds_after"], f"  (new units {m['new_proved_total']})")
    if FAIL:
        print("VERIFICATION FAILED:", len(FAIL), "check(s)")
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
