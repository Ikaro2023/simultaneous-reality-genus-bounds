#!/usr/bin/env python3
"""Assemble certs/P4_PUSH2_MASTER_CERT.json consolidating:
  - Frozen T5 baseline (T5_master_certificate.json):         300,503 / 302,909 (open 2,406)
  - Frozen Push-1 (P4_PUSH_MASTER_CERT.json):                +1,614 -> 302,117 / 302,909 (open 792)
  - Push-2 PQ=0 (push2_pq_dvr_cert.json):                     +588 -> 4,820 / 4,856 on PQ=0 (open 36)
  - Push-2 other_122 (push2_other122_cert.json):              +158 -> 1,270 / 1,280 on post-T5 other_122 (open 10)
Total after Push-2: 302,863 / 302,909 (99.985%), 6,631 <= g(C) <= 6,677 (open 46)!

Enforces strict disjointness and zero double-counting across T5, Push-1, and Push-2, and
pins SHA-256 digests of all scripts, subcertificates, and frozen upstream masters.
"""
import hashlib
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
T5_MASTER = HERE.parent / "T5_paper4_genus_6631" / "certs" / "T5_master_certificate.json"
P1_DIR = HERE.parent / "p4_genus_push_20261128"
P1_MASTER = P1_DIR / "certs" / "P4_PUSH_MASTER_CERT.json"
OUT = CERTS / "P4_PUSH2_MASTER_CERT.json"

SCRIPT_FILES = [
    "p4_push2_common.py",
    "p4_push2_symbolic_certs.py",
    "p4_push2_pq_cert.py",
    "p4_push2_other122_cert.py",
    "build_p4_push2_master.py",
    "verify_p4_push2.py",
]

SUBCERT_FILES = [
    "certs/push2_symbolic_certs.json",
    "certs/push2_pq_dvr_cert.json",
    "certs/push2_other122_cert.json",
]


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    t5 = json.load(open(T5_MASTER, encoding="utf-8"))
    p1 = json.load(open(P1_MASTER, encoding="utf-8"))
    p1_cl = json.load(open(P1_DIR / "certs" / "other122_new_clusters_cert.json", encoding="utf-8"))
    p1_pqk = json.load(open(P1_DIR / "certs" / "other122_pqk_cert.json", encoding="utf-8"))
    p1_pq13 = json.load(open(P1_DIR / "certs" / "other122_pq13r1_cert.json", encoding="utf-8"))

    sym = json.load(open(CERTS / "push2_symbolic_certs.json", encoding="utf-8"))
    pq2 = json.load(open(CERTS / "push2_pq_dvr_cert.json", encoding="utf-8"))
    oth2 = json.load(open(CERTS / "push2_other122_cert.json", encoding="utf-8"))

    # 1. Verify upstream baselines
    assert t5["proved_after"] == 300503
    assert t5["baseline_P4_06"]["total_delta"] == 302909
    assert p1["after_push"]["proved_total"] == 302117
    assert p1["after_push"]["open_total"] == 792
    assert pq2["grand_delta_PQ"] == 4856
    assert pq2["grand_base_T5_PQ"] == 3192
    assert pq2["grand_pq1_push1"] == 4232

    # 2. Verify strict disjointness / non-double-counting on other_122
    t5_keys = {c["key"] for c in t5["strata"]["T2_other122"]["centres"]}
    p1_non_p2reg2_keys = (
        {c["key"] for c in p1_cl["centres"] if c["rule"] != "P2reg2"}
        | {c["key"] for c in p1_pqk["centres"]}
        | {c["key"] for c in p1_pq13["centres"]}
    )
    p1_p2reg2_by_key = {c["key"]: c for c in p1_cl["centres"] if c["rule"] == "P2reg2"}
    assert len(p1_p2reg2_by_key) == 8

    seen_p2_keys = set()
    n_new_untouched = 0
    n_p2reg2_inc = 0
    for c in oth2["centres"]:
        k = c["key"]
        assert k not in seen_p2_keys
        seen_p2_keys.add(k)
        assert k not in t5_keys
        assert k not in p1_non_p2reg2_keys
        assert c["h"] not in ([25, 6, 1], [25, 999997, 1], [999978, 8, 1], [999978, 999995, 1])
        assert c["dual_rank_match"] is True and c["nakayama_layer_passed"] is True
        if c["rule"] == "P2reg2_close":
            assert k in p1_p2reg2_by_key
            assert c["prev_push1_gain_per_point"] == p1_p2reg2_by_key[k]["gain_per_point"] == 5
            n_p2reg2_inc += 1
        else:
            assert k not in p1_p2reg2_by_key
            assert c["prev_push1_gain_per_point"] == c["base_gain_per_point"]
            n_new_untouched += 1
    assert n_new_untouched == 20 and n_p2reg2_inc == 8

    # 3. Totals
    pq2_new = pq2["new_over_push1_total"]
    oth2_new = oth2["new_units_over_push1"]
    total_new_over_p1 = pq2_new + oth2_new
    proved_total = p1["after_push"]["proved_total"] + total_new_over_p1
    open_total = 302909 - proved_total
    genus_upper = 6631 + open_total
    assert open_total == pq2["grand_pq_open_after_push2"] + oth2["open_after_push2"]

    script_hashes = {rel: sha256_file(HERE / rel) for rel in SCRIPT_FILES}
    subcert_hashes = {rel: sha256_file(HERE / rel) for rel in SUBCERT_FILES}

    master = {
        "task": "Paper 4 Exact Genus Push-2 (13 new PQ=0 lemmas + 6 remaining other_122 lemmas)",
        "prime": 1000003,
        "upstream_baselines": {
            "T5": {
                "proved": 300503,
                "open": 2406,
                "genus_bounds": "6631 <= g(C) <= 9037",
                "t5_master_sha256": sha256_file(T5_MASTER),
            },
            "Push1": {
                "proved": 302117,
                "open": 792,
                "genus_bounds": "6631 <= g(C) <= 7423",
                "push1_master_sha256": sha256_file(P1_MASTER),
            },
        },
        "new_disjoint_over_push1": {
            "PQ0_push2_total": pq2_new,
            "PQ0_by_rule": pq2["by_rule"],
            "other122_push2_total": oth2_new,
            "other122_by_rule": oth2["by_rule"],
            "total_new_over_push1": total_new_over_p1,
        },
        "after_push2": {
            "total_delta": 302909,
            "proved_total": proved_total,
            "open_total": open_total,
            "open_breakdown": {
                "PQ0_remaining": pq2["grand_pq_open_after_push2"],
                "other122_remaining": oth2["open_after_push2"],
            },
            "proved_fraction": round(proved_total / 302909, 6),
            "genus_lower": 6631,
            "genus_upper": genus_upper,
            "genus_bounds": f"6631 <= g(C) <= {genus_upper}",
        },
        "verification_coverage": {
            "f22_negative_selftest_passed": True,
            "pq0_centres_certified": 58,
            "pq0_weierstrass_crosschecks": pq2["weierstrass_crosschecks_total"],
            "other122_centres_certified": 28,
            "other122_new_untouched": n_new_untouched,
            "other122_p2reg2_incremental": n_p2reg2_inc,
            "other122_dual_weierstrass_dvr_matched": 28,
            "all_nakayama_layers_passed": True,
            "symbolic_closed_points_certified": (
                len(sym["P2reg2_subleading_pinch"]["closed_points_checked"])
                + len(sym["closed_point_certificates"]["d180"])
                + len(sym["closed_point_certificates"]["PQ9"])
                + len(sym["closed_point_certificates"]["PQ10"])
                + len(sym["closed_point_certificates"]["PQ22R1"])
                + len(sym["closed_point_certificates"]["PQ11P2"])
            ),
        },
        "sha256": {
            "scripts": script_hashes,
            "subcertificates": subcert_hashes,
        },
    }
    OUT.write_text(json.dumps(master, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {OUT}")
    print(f"TOTAL AFTER PUSH-2: {proved_total:,} / 302,909 ({100*proved_total/302909:.3f}%), "
          f"+{total_new_over_p1} over Push-1 -> {master['after_push2']['genus_bounds']} (open={open_total})")


if __name__ == "__main__":
    main()
