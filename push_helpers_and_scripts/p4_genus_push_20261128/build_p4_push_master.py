#!/usr/bin/env python3
"""Assemble certs/P4_PUSH_MASTER_CERT.json combining:
  - Frozen T5 baseline (300,503 / 302,909 proved; 6,631 <= g(C) <= 9,037)
  - New Theorem PQ-All (58 centers over P(R)Q(R)=0: +1,040 disjoint units over T5)
  - New six other_122 cluster lemmas (C1, P1R2, P1R3, P2R2, P2reg2, P3: disjoint from T5's C2/C3/C4 and from PQ=0)
  - Optional additional PQ^k other_122 lemmas if present in certs/other122_pqk_cert.json.

Strictly verifies pairwise disjointness of all strata against T5_master_certificate.json and
records SHA-256 digests of all scripts and sub-certificates.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
T5_MASTER = HERE.parent / "T5_paper4_genus_6631" / "certs" / "T5_master_certificate.json"
OUT = CERTS / "P4_PUSH_MASTER_CERT.json"


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    t5 = json.load(open(T5_MASTER, encoding="utf-8"))
    pq_thm = json.load(open(CERTS / "theorem_pq_all_cert.json", encoding="utf-8"))
    pq_dvr = json.load(open(CERTS / "pq_all_dvr_cert.json", encoding="utf-8"))
    cl_thm = json.load(open(CERTS / "new_cluster_lemmas_cert.json", encoding="utf-8"))
    cl_dvr = json.load(open(CERTS / "other122_new_clusters_cert.json", encoding="utf-8"))

    # 1. Verify baseline continuity with T5_master_certificate.json
    assert t5["proved_after"] == 300503
    assert t5["open_after"] == 2406
    assert t5["genus_upper_after"] == 9037
    assert t5["strata"]["T3_PQ0"]["proved_new"] == 3192
    assert pq_dvr["grand_delta_PQ"] == 4856
    assert pq_dvr["grand_base_T5_PQ"] == 3192

    # 2. Verify disjointness of new other_122 centers from T5's C2/C3/C4 and from PQ=0 / L_pm
    t5_o122_keys = {c["key"] for c in t5["strata"]["T2_other122"]["centres"]}
    t5_o122_cfgs = {c["config"] for c in t5["strata"]["T2_other122"]["centres"]}
    pq_hs = {(25, 6, 1), (25, 999997, 1)}
    lpm_hs = {(999978, 8, 1), (999978, 999995, 1)}
    seen_new_keys = set()
    for c in cl_dvr["centres"]:
        k = c["key"]
        assert k not in t5_o122_keys, f"Overlap with T5 other_122: {k}"
        assert c["config"] not in t5_o122_cfgs, f"Overlap with T5 config: {c['config']}"
        assert tuple(c["h"]) not in pq_hs and tuple(c["h"]) not in lpm_hs, f"Overlap with PQ/Lpm: {c['h']}"
        assert k not in seen_new_keys, f"Duplicate new centre key: {k}"
        seen_new_keys.add(k)
        # Also verify T5 had proved_new == 0 on this config!
        t5_cfg = t5["strata"]["T2_other122"]["by_config"][c["config"]]
        assert t5_cfg["proved_new"] == 0, f"T5 already credited config {c['config']}"

    # Verify per-config new units <= T5 open_before
    for cfg, rec in cl_dvr["by_config"].items():
        t5_cfg = t5["strata"]["T2_other122"]["by_config"][cfg]
        assert rec["open_before"] == t5_cfg["open_before"], (cfg, rec, t5_cfg)
        assert 0 <= rec["proved_new"] <= t5_cfg["open_before"]

    # Optional PQ^k certs in other_122 (PQ11R3 + PQ13R1)
    extra_pqk_new = 0
    extra_by_rule = {}
    extra_subcerts = []
    for fname in ("other122_pqk_cert.json", "other122_pq13r1_cert.json"):
        p = CERTS / fname
        if p.exists():
            d = json.load(open(p, encoding="utf-8"))
            for c in d["centres"]:
                k = c["key"]
                assert k not in t5_o122_keys and k not in seen_new_keys, f"Overlap: {k}"
                assert tuple(c["h"]) not in pq_hs and tuple(c["h"]) not in lpm_hs
                assert t5["strata"]["T2_other122"]["by_config"][c["config"]]["proved_new"] == 0
                seen_new_keys.add(k)
                extra_by_rule[c["rule"]] = extra_by_rule.get(c["rule"], 0) + c["new_units"]
            extra_pqk_new += d["proved_new"]
            extra_subcerts.append(f"certs/{fname}")

    pq_new = pq_dvr["new_over_T5_total"]
    cl_new = cl_dvr["proved_new"]
    total_new_over_t5 = pq_new + cl_new + extra_pqk_new
    proved_after = t5["proved_after"] + total_new_over_t5
    open_after = 302909 - proved_after
    genus_upper_after = 6631 + open_after

    # Open breakdown
    open_pq = pq_dvr["grand_pq_open"]
    open_other122 = 742 - cl_new - extra_pqk_new
    assert open_pq + open_other122 == open_after

    script_files = [
        "p4_pq_all_theorem.py",
        "p4_pq_dvr_replay.py",
        "p4_new_cluster_lemmas.py",
        "p4_apply_new_clusters.py",
        "p4_pq11r3_cert.py",
        "p4_pq13r1_cert.py",
        "build_p4_push_master.py",
        "verify_p4_push.py",
    ]
    subcert_files = [
        "certs/theorem_pq_all_cert.json",
        "certs/pq_all_dvr_cert.json",
        "certs/new_cluster_lemmas_cert.json",
        "certs/other122_new_clusters_cert.json",
    ] + extra_subcerts

    master = {
        "task": "Paper 4 exact genus push (post-T5): Theorem PQ-All + six new other_122 cluster lemmas",
        "prime": 1000003,
        "baseline_T5": {
            "t5_master_sha256": sha256_file(T5_MASTER),
            "total_delta": 302909,
            "proved": 300503,
            "open": 2406,
            "genus_lower": 6631,
            "genus_upper": 9037,
        },
        "new_disjoint_over_T5": {
            "PQ_All_total": pq_new,
            "PQ_All_finite_b_ne_neg2": pq_dvr["new_over_T5_finite"],
            "PQ_All_b_inf": pq_dvr["new_over_T5_binf"],
            "other122_new_clusters": cl_new,
            "other122_by_rule": {**cl_dvr["by_rule"], **extra_by_rule},
            "other122_pqk_extra": extra_pqk_new,
            "total_new": total_new_over_t5,
        },
        "after_push": {
            "proved_total": proved_after,
            "total_delta": 302909,
            "proved_fraction": round(proved_after / 302909, 6),
            "open_total": open_after,
            "open_breakdown": {
                "PQ0_remaining": open_pq,
                "other122_remaining": open_other122,
            },
            "genus_lower": 6631,
            "genus_upper": genus_upper_after,
            "genus_bounds": f"6631 <= g(C) <= {genus_upper_after}",
        },
        "disjointness_checks": {
            "pq_base_matches_T5_3192": True,
            "other122_centres_disjoint_from_T5_and_PQ_and_Lpm": True,
            "all_other122_configs_had_zero_T5_credit": True,
            "weierstrass_pq_crosschecks_passed": sum(len(p["weierstrass_crosschecks"]) for p in pq_dvr["places"]),
        },
        "sha256": {
            "scripts": {f: sha256_file(HERE / f) for f in script_files if (HERE / f).exists()},
            "subcertificates": {f: sha256_file(HERE / f) for f in subcert_files if (HERE / f).exists()},
        },
    }
    OUT.write_text(json.dumps(master, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(master["after_push"], indent=2))
    print(f"Wrote {OUT}")


if __name__ == "__main__":
    main()
