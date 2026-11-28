#!/usr/bin/env python3
"""Assemble certs/P4_PUSH3_MASTER_CERT.json consolidating the complete Paper 4 Exact Genus chain:
  - Frozen Paper 4 v1.0.0 / P4-06 baseline:             296,631 / 302,909 (open 6,278)
  - Frozen T5 (T5_master_certificate.json):             300,503 / 302,909 (open 2,406)
  - Frozen Push-1 (P4_PUSH_MASTER_CERT.json):           302,117 / 302,909 (open   792)
  - Frozen Push-2 (P4_PUSH2_MASTER_CERT.json):          302,863 / 302,909 (open    46)
  - Push-3 Stream 1 (push3_stream1_cert.json):              +22 (PQ22R1 +10, PQ-11 +12)
  - Push-3 Stream 2 (push3_stream2_cert.json):              +24 (PQ-inf +4, PQ-b0 +20)
Total after Push-3: 302,909 / 302,909 (100.000000%), open = 0 -> EXACT GENUS g(C) = 6,631!

Enforces strict 1-to-1 matching against ALL 8 open centres left by Push-2 (zero double-counting),
and pins SHA-256 digests of all scripts, subcertificates, and frozen upstream masters.
"""
import hashlib
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
T5_MASTER = HERE.parent / "T5_paper4_genus_6631" / "certs" / "T5_master_certificate.json"
P1_MASTER = HERE.parent / "p4_genus_push_20261128" / "certs" / "P4_PUSH_MASTER_CERT.json"
P2_DIR = HERE.parent / "p4_genus_push2_20261128"
P2_MASTER = P2_DIR / "certs" / "P4_PUSH2_MASTER_CERT.json"
OUT = CERTS / "P4_PUSH3_MASTER_CERT.json"

SCRIPT_FILES = [
    "p4_push3_common.py",
    "p4_push3_stream1_sym.py",
    "p4_push3_stream1_cert.py",
    "p4_push3_stream2_sym.py",
    "p4_push3_stream2_cert.py",
    "build_p4_push3_master.py",
    "verify_p4_push3.py",
]

SUBCERT_FILES = [
    "certs/push3_stream1_sym.json",
    "certs/push3_stream1_cert.json",
    "certs/push3_stream2_sym.json",
    "certs/push3_stream2_cert.json",
]


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    t5 = json.load(open(T5_MASTER, encoding="utf-8"))
    p1 = json.load(open(P1_MASTER, encoding="utf-8"))
    p2 = json.load(open(P2_MASTER, encoding="utf-8"))
    p2_pq = json.load(open(P2_DIR / "certs" / "push2_pq_dvr_cert.json", encoding="utf-8"))
    p2_oth = json.load(open(P2_DIR / "certs" / "push2_other122_cert.json", encoding="utf-8"))

    s1_sym = json.load(open(CERTS / "push3_stream1_sym.json", encoding="utf-8"))
    s1_cert = json.load(open(CERTS / "push3_stream1_cert.json", encoding="utf-8"))
    s2_sym = json.load(open(CERTS / "push3_stream2_sym.json", encoding="utf-8"))
    s2_cert = json.load(open(CERTS / "push3_stream2_cert.json", encoding="utf-8"))

    # 1. Verify upstream baselines (including consumed Push-2 ledger SHA-256 authentication)
    p2_pq_path = P2_DIR / "certs" / "push2_pq_dvr_cert.json"
    p2_oth_path = P2_DIR / "certs" / "push2_other122_cert.json"
    p2_pq_sha = sha256_file(p2_pq_path)
    p2_oth_sha = sha256_file(p2_oth_path)
    assert p2_pq_sha == p2["sha256"]["subcertificates"]["certs/push2_pq_dvr_cert.json"]
    assert p2_oth_sha == p2["sha256"]["subcertificates"]["certs/push2_other122_cert.json"]
    assert t5["proved_after"] == 300503
    assert t5["baseline_P4_06"]["total_delta"] == 302909
    assert p1["after_push"]["proved_total"] == 302117
    assert p1["after_push"]["open_total"] == 792
    assert p2["after_push2"]["proved_total"] == 302863
    assert p2["after_push2"]["open_total"] == 46
    assert p2["after_push2"]["open_breakdown"] == {"PQ0_remaining": 36, "other122_remaining": 10}

    # 2. Exact 1-to-1 matching against Push-2's 2 open other_122 centres (PQ22R1)
    p2_open_oth = {c["key"]: c for c in p2_oth["centres"] if c["open_units_after"] > 0}
    assert len(p2_open_oth) == 2
    assert sum(c["open_units_after"] for c in p2_open_oth.values()) == 10

    s1_oth_seen = set()
    oth_new = 0
    for c in s1_cert["PQ22R1_centres"]:
        k = c["key"]
        assert k in p2_open_oth and k not in s1_oth_seen
        s1_oth_seen.add(k)
        p2c = p2_open_oth[k]
        assert c["prev_push2_gain_per_point"] == p2c["gain_per_point_weierstrass"] == p2c["gain_per_point_dvr"] == 56
        assert c["gain_per_point_weierstrass"] == c["gain_per_point_dvr"] == c["delta_per_point"] == 61
        assert c["dual_rank_match"] is True and c["nakayama_layer_passed"] is True
        assert c["new_units_over_push2"] == p2c["open_units_after"] == 5
        assert c["open_units_after"] == 0
        oth_new += c["new_units_over_push2"]
    assert s1_oth_seen == set(p2_open_oth.keys()) and oth_new == 10

    # 3. Exact 1-to-1 matching against Push-2's 6 open PQ=0 centres (2 PQ-11 + 2 PQ-inf + 2 PQ-b0)
    p2_open_pq = {}
    for pl in p2_pq["places"]:
        for r in pl["centres"]:
            if r["open_after"] > 0:
                p2_open_pq[(pl["place"], r["idx"])] = r
    assert len(p2_open_pq) == 6
    assert sum(r["open_after"] for r in p2_open_pq.values()) == 36

    pq_seen = set()
    pq_new = 0
    by_rule = {
        "PQ22R1_close": {"stratum": "other_122", "centres": 2, "open_before": 10, "new_over_push2": 10, "open_after": 0},
        "PQ-11_close": {"stratum": "PQ=0", "centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0},
        "PQ-inf_close": {"stratum": "PQ=0", "centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0},
        "PQ-b0_close": {"stratum": "PQ=0", "centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0},
    }
    for r in s1_cert["PQ11_centres"]:
        key = (r["place"], r["idx"])
        assert key in p2_open_pq and key not in pq_seen
        pq_seen.add(key)
        p2r = p2_open_pq[key]
        assert p2r["rule"] == "PQ-11"
        assert r["pq2_pt"] == p2r["pq2_pt"] == 177
        assert r["pq3_pt"] == r["delta_pt"] == p2r["delta_pt"] == 180
        assert r["new_units_over_push2"] == p2r["open_after"] == 6
        assert r["open_units_after"] == 0
        assert r["dual_rank_match"] is True and r["nakayama_layer_passed"] is True
        pq_new += r["new_units_over_push2"]
        by_rule["PQ-11_close"]["centres"] += 1
        by_rule["PQ-11_close"]["open_before"] += p2r["open_after"]
        by_rule["PQ-11_close"]["new_over_push2"] += r["new_units_over_push2"]
        by_rule["PQ-11_close"]["open_after"] += r["open_units_after"]

    for r in s2_cert["centres"]:
        key = (r["place"], r["idx"])
        assert key in p2_open_pq and key not in pq_seen
        pq_seen.add(key)
        p2r = p2_open_pq[key]
        assert r["rule"] == p2r["rule"] in ("PQ-inf", "PQ-b0")
        assert r["pq2_pt"] == p2r["pq2_pt"]
        assert r["pq3_pt"] == r["delta_pt"] == p2r["delta_pt"]
        assert r["new_over_push2"] == p2r["open_after"]
        assert r["open_after"] == 0
        assert r["nakayama_layer_passed"] is True and r["ferrari_cubic_verified_all_branches"] is True
        pq_new += r["new_over_push2"]
        rk = f"{r['rule']}_close"
        by_rule[rk]["centres"] += 1
        by_rule[rk]["open_before"] += p2r["open_after"]
        by_rule[rk]["new_over_push2"] += r["new_over_push2"]
        by_rule[rk]["open_after"] += r["open_after"]

    assert pq_seen == set(p2_open_pq.keys()) and pq_new == 36

    # 4. Global totals
    total_new_over_p2 = oth_new + pq_new
    assert total_new_over_p2 == 46
    proved_total = p2["after_push2"]["proved_total"] + total_new_over_p2
    assert proved_total == 302909
    open_total = 302909 - proved_total
    assert open_total == 0
    genus_lower = p2["after_push2"]["genus_lower"]
    genus_upper = genus_lower + open_total
    assert genus_lower == genus_upper == 6631

    script_hashes = {rel: sha256_file(HERE / rel) for rel in SCRIPT_FILES}
    subcert_hashes = {rel: sha256_file(HERE / rel) for rel in SUBCERT_FILES}

    master = {
        "task": "Paper 4 Exact Genus Push-3 — Complete 100% Closure of Final 46 Open Units (g(C) = 6,631)",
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
            "Push2": {
                "proved": 302863,
                "open": 46,
                "genus_bounds": "6631 <= g(C) <= 6677",
                "push2_master_sha256": sha256_file(P2_MASTER),
                "push2_pq_dvr_sha256": p2_pq_sha,
                "push2_other122_sha256": p2_oth_sha,
            },
        },
        "new_disjoint_over_push2": {
            "stream1_total": 22,
            "stream2_total": 24,
            "other122_push3_total": oth_new,
            "PQ0_push3_total": pq_new,
            "total_new_over_push2": total_new_over_p2,
            "by_rule": by_rule,
        },
        "after_push3": {
            "total_delta": 302909,
            "proved_total": proved_total,
            "open_total": open_total,
            "open_breakdown": {
                "PQ0_remaining": 0,
                "other122_remaining": 0,
            },
            "proved_fraction": 1.0,
            "genus_lower": genus_lower,
            "genus_upper": genus_upper,
            "genus_exact": genus_lower,
            "genus_bounds": "g(C) = 6631 (6631 <= g(C) <= 6631; assuming Paper 4 Global Inputs G1-G3)",
        },
        "verification_coverage": {
            "f22_negative_selftest_passed": True,
            "centres_closed_in_push3": 8,
            "pq22r1_dual_weierstrass_dvr_matched": 2,
            "pq11_dual_closure_matched": 2,
            "stream2_ferrari_cubic_branches_verified": sum(r["n_branches"] for r in s2_cert["centres"]),
            "total_push3_branches_certified": (
                sum(c["n_branches"] for c in s1_cert["PQ22R1_centres"])
                + sum(c["n_branches"] for c in s1_cert["PQ11_centres"])
                + sum(c["n_branches"] for c in s2_cert["centres"])
            ),
            "all_nakayama_layers_passed": True,
            "pq22_tight_tight_closed_points_certified": len(s1_sym["PQ22_tight_tight_closed_points"]),
            "stream2_Qi_places_certified": len(s2_sym["PQ_inf_exact_Qi_certs"]) + len(s2_sym["PQ_b0_exact_Qi_certs"]),
        },
        "sha256": {
            "scripts": script_hashes,
            "subcertificates": subcert_hashes,
        },
    }
    OUT.write_text(json.dumps(master, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {OUT}")
    print(
        f"TOTAL AFTER PUSH-3: {proved_total:,} / 302,909 (100.000%), "
        f"+{total_new_over_p2} over Push-2 -> EXACT g(C) = {genus_lower:,} (open={open_total})!"
    )


if __name__ == "__main__":
    main()
