"""P4-06 verifier: certified arithmetic delta gains at the 125 remaining special base places.

Assumes only Global Inputs (G1)-(G3) and the lemmas proved in Paper 4 (Prop. 2.1, Lemmas 3.1-3.3).
Gains are counted via Prop. 2.1: a function proved integral over the arithmetic local ring (by a
centred-valuation argument valid for EVERY rank-one valuation centred at the point) has reduction
N/D in the special order, and dim_k(A_c[gens]/A_c) is a lower bound for the arithmetic gain there.

Stages (each asserting):
  L  symbolic + finite-field lemmas: F_* structure, Lemma T (t-dominant regime exclusion) at
     R = inf, 0, 5, -5 (fails, honestly recorded, at R^2 +- 8R - 25), triple-cluster identity.
  A  base algebra [t, tau] (finite b) / [t/b, tau/b] (b = inf) at all 122 places + R = inf
     (run_base_sweep.py -> base_sweep.json).
  B  rule-based centred-valuation generators RA/RB/RD/RE at the remaining centres
     (p4_stage2.py -> stage2.json).
  C  complete resolution of R = inf and R = 0 (p4_rinf_r0.py -> rinf_r0_cert.json).
Usage:  python verify_p4_06_base_and_rinf.py [--recompute]
  --recompute re-runs stages A, B, C from scratch (about 1.5 h); otherwise their JSON outputs are
  re-validated (structure, totals, digests) and the lemma stage L is recomputed.
"""
import sys, json, hashlib, subprocess
sys.dont_write_bytecode = True
from pathlib import Path
from p4_common import input_digests

HERE = Path(__file__).resolve().parent
PY = sys.executable
PROVED_D14 = {"[0, 1]": "Lemma T (R=0)", "[999998, 1]": "Lemma T (R=5)", "[5, 1]": "Lemma T (R=-5)"}
UNPROVED_D14 = {"[999978, 8, 1]": "R^2+8R-25 (Lemma T not excluded: root collides with R)",
                "[999978, 999995, 1]": "R^2-8R-25 (Lemma T not excluded: root collides with R)"}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    if "--recompute" in sys.argv:
        for f in ("base_sweep.json", "base_sweep.partial.json", "stage2.json", "stage2.partial.json"):
            (HERE / f).unlink(missing_ok=True)
        for script in ("run_base_sweep.py", "p4_stage2.py", "p4_rinf_r0.py"):
            subprocess.run([PY, "-B", script], cwd=HERE, check=True)

    # ---- Stage L ----
    from p4_lemmas import certify_symbolic, certify_regimes
    from p4_cluster3 import certify as certify_c3
    symb, _, _ = certify_symbolic()
    reg = certify_regimes()
    for k in ("R=inf", "R=0", "R=5", "R=-5"):
        assert reg[k]["excluded"], k
    for k in ("R^2+8R-25", "R^2-8R-25"):
        assert not reg[k]["excluded"]
    c3 = certify_c3()
    assert c3["res_unit_mod_p"] and c3["Theta_min_degree"] >= 3

    # ---- Stage A ----
    sweep = json.load(open(HERE / "base_sweep.json"))
    others = [r for r in sweep if r["h"] is not None]
    rinf = [r for r in sweep if r["h"] is None][0]
    assert len(others) == 122
    assert sum(r["delta"] for r in others) == 5014, "G2 census mismatch (other 122)"
    assert rinf["delta"] == 69

    def status(r):
        hs = str(r["h"])
        if not r["in_D14"]:
            return "proved:l(r0) unit"
        if hs in PROVED_D14:
            return "proved:" + PROVED_D14[hs]
        assert hs in UNPROVED_D14
        return "open:" + UNPROVED_D14[hs]

    # ---- Stage B ----
    st2 = json.load(open(HERE / "stage2.json"))
    st2_by_key = {}
    for rec in st2:
        st2_by_key.setdefault(str(rec["h"]), []).append(rec)

    # ---- Stage C ----
    rr = json.load(open(HERE / "rinf_r0_cert.json"))
    rr = {x["place"]: x for x in rr}
    assert rr["R=inf"]["gain"] == 69 and rr["R=0"]["gain"] == 69

    places = []
    tot = {"other122_delta": 0, "other122_proved_base": 0, "other122_proved_final": 0,
           "other122_open_D14_delta": 0}
    open_centres = []
    for r in others:
        stt = status(r)
        hs = str(r["h"])
        base = sum(c["base_gain_total"] for c in r["centres"])
        recs2 = st2_by_key.get(hs, [])
        if hs == "[0, 1]":
            final = rr["R=0"]["gain"]
        else:
            final = 0
            it = iter(recs2)
            for c in r["centres"]:
                if c["base_gain_per_point"] >= c["delta_per_point"]:
                    final += c["delta_total"]
                    continue
                s2 = next(it)
                assert (s2["kind"], s2["mu"], s2["delta_per_point"]) == (c["kind"], c["mu"], c["delta_per_point"])
                assert s2["base_gain"] == c["base_gain_per_point"]
                final += c["geom_points"] * s2["gain"]
                if s2["gain"] < c["delta_per_point"]:
                    open_centres.append({"h": r["h"], "kind": c["kind"], "mu": c["mu"], "delta_per_point": c["delta_per_point"],
                                         "geom_points": c["geom_points"], "proved_per_point": s2["gain"],
                                         "open_units": c["geom_points"] * (c["delta_per_point"] - s2["gain"]),
                                         "configs": s2["configs"], "rule": s2["rule"]})
        tot["other122_delta"] += r["delta"]
        if stt.startswith("proved"):
            tot["other122_proved_base"] += base
            tot["other122_proved_final"] += final
        else:
            tot["other122_open_D14_delta"] += r["delta"]
            open_centres.append({"h": r["h"], "kind": "binf", "mu": 2, "delta_per_point": 1, "geom_points": r["delta"],
                                 "proved_per_point": 0, "open_units": r["delta"], "configs": ["D14: t/b integrality unproved"],
                                 "rule": None})
        places.append({"h": r["h"], "m_disc": r["m_disc"], "deg_P": r["deg_P"], "status": stt,
                       "delta": r["delta"], "base_gain": base if stt.startswith("proved") else 0,
                       "final_gain": final if stt.startswith("proved") else 0})

    proved_new = tot["other122_proved_final"] + rr["R=inf"]["gain"]
    remaining = 9939 - proved_new
    upper = 6631 + remaining
    cert = {
        "task": "P4-06",
        "prime": 1000003,
        "inputs_sha256": input_digests(),
        "artifact_sha256": {f: sha(HERE / f) for f in ("base_sweep.json", "stage2.json", "rinf_r0_cert.json")},
        "script_sha256": {f: sha(HERE / f) for f in sorted(p.name for p in HERE.glob("*.py") if not p.name.startswith("_"))},
        "lemmas": {"symbolic": symb, "lemma_T": reg, "triple_cluster_identity": c3},
        "totals": {
            **tot,
            "Rinf_delta": 69, "Rinf_base_gain": rinf["base_gain"], "Rinf_proved": rr["R=inf"]["gain"],
            "PQ_delta": 4856, "PQ_proved": 0,
            "previously_open_units": 9939,
            "newly_proved_units": proved_new,
            "remaining_open_units": remaining,
            "genus_upper_bound_old": 16570,
            "genus_upper_bound_new": upper,
        },
        "places": places,
        "open_centres_other122": sorted(open_centres, key=lambda x: -x["open_units"]),
    }
    assert remaining == 4856 + (tot["other122_delta"] - tot["other122_proved_final"])
    out = HERE / "p4_06_certificate.json"
    out.write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n", newline="\n")
    print(json.dumps(cert["totals"], indent=1))


if __name__ == "__main__":
    main()
