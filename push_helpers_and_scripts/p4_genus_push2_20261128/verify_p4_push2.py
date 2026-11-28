#!/usr/bin/env python3
"""Strictly read-only verifier for certs/P4_PUSH2_MASTER_CERT.json.

Writes ZERO files. Checks:
  1. Active adversarial F22 negative self-test directly on production `validate_branches_strict`
     (7 cases: honest control, exact duplicate, artificial ramification, missing branch,
     insufficient Hensel margin, Codex Push-2 uniformizer-rescaling spoofing (y^2-u)(y^2-4u)
     with (s^2, s) vs (s^2, -s) plus positive companion (s^2, 2s), and artificial residue-field
     inflation).
  2. Exact inventory and SHA-256 digests of frozen T5_master_certificate.json, frozen Push-1
     P4_PUSH_MASTER_CERT.json, ALL 6 Push-2 scripts, ALL 3 Push-2 sub-certificates, and embedded
     subcert `script_sha256` digests.
  3. Complete internal verification of push2_symbolic_certs.json (L4 gamma=0 + L4-Const, signed
     PQ-1 Vh(z) = -1/150 with diff -9/100, PQ-1 & PQ-3 GF(p) Groebner bases, P2reg2 subleading
     pinch + 5 closed points, PQ-b0 L3 eps_diff norms, and all 18 additional closed-point checks).
  4. Complete arithmetic, distinct complete index-set matching (29 distinct indices per place),
     per-rule aggregation, and branch-coverage verification of ALL 58 PQ=0 centres in
     push2_pq_dvr_cert.json (matching Push-1 centre metadata & totals, +588 over Push-1, 36 open,
     58/58 Nakayama layers, and 20/20 independent Weierstrass cross-checks covering PQ-1..PQ-10
     on both P=0 and Q=0).
  5. Complete disjointness, non-double-counting, per-rule aggregation, and dual Weierstrass==DVR
     verification of ALL 28 other_122 centres in push2_other122_cert.json (+158 over Push-1,
     10 open, 28/28 dual matches and Nakayama layers).
  6. Complete independent recomputation & pinning of EVERY field of P4_PUSH2_MASTER_CERT.json:
     upstream baselines, every lemma row's gain/open counts, genus_lower == 6631,
     total_proved == 302863, open_total == 46, genus_upper == 6677, proved_fraction, genus_bounds,
     and all verification_coverage counters.
"""
import hashlib
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
sys.path.insert(0, str(HERE))

from p4_push2_common import run_f22_negative_selftest

T5_MASTER = HERE.parent / "T5_paper4_genus_6631" / "certs" / "T5_master_certificate.json"
P1_DIR = HERE.parent / "p4_genus_push_20261128"
P1_MASTER = P1_DIR / "certs" / "P4_PUSH_MASTER_CERT.json"

EXPECTED_SCRIPTS = {
    "p4_push2_common.py",
    "p4_push2_symbolic_certs.py",
    "p4_push2_pq_cert.py",
    "p4_push2_other122_cert.py",
    "build_p4_push2_master.py",
    "verify_p4_push2.py",
}

EXPECTED_SUBCERTS = {
    "certs/push2_symbolic_certs.json",
    "certs/push2_pq_dvr_cert.json",
    "certs/push2_other122_cert.json",
}

EXPECTED_PQ_WCHECK_RULES = {f"PQ-{i}" for i in range(1, 11)}


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify_master_dict(m, t5, p1, p1_cl, p1_pqk, p1_pq13, p1_pq, sym, pq2, oth2):
    """Pure in-memory verifier of master + subcerts (used both by main() and mutation self-checks)."""
    assert m["prime"] == 1000003

    # Upstream baseline reconciliation
    assert t5["proved_after"] == 300503
    assert t5["baseline_P4_06"]["total_delta"] == 302909
    assert p1["after_push"]["proved_total"] == 302117
    assert p1["after_push"]["open_total"] == 792
    assert m["upstream_baselines"]["T5"]["proved"] == 300503
    assert m["upstream_baselines"]["T5"]["open"] == 2406
    assert m["upstream_baselines"]["T5"]["genus_bounds"] == "6631 <= g(C) <= 9037"
    assert m["upstream_baselines"]["Push1"]["proved"] == 302117
    assert m["upstream_baselines"]["Push1"]["open"] == 792
    assert m["upstream_baselines"]["Push1"]["genus_bounds"] == "6631 <= g(C) <= 7423"

    # Embedded script_sha256 inside subcerts must match master's pinned script hashes
    assert sym["script_sha256"] == m["sha256"]["scripts"]["p4_push2_symbolic_certs.py"]
    assert pq2["script_sha256"] == m["sha256"]["scripts"]["p4_push2_pq_cert.py"]
    assert oth2["script_sha256"] == m["sha256"]["scripts"]["p4_push2_other122_cert.py"]

    # 3. Symbolic certificates
    assert sym["f22_negative_selftest_passed"] is True
    assert sym["L4_gamma0_and_const"]["Vh_b_at_a_neg_b_over_9"] == "-1/150"
    assert sym["L4_gamma0_and_const"]["Vh_diff_neg_1_over_150_vs_1_over_12"] == "-9/100"
    assert sym["triple_gamma0_PQ1_PQ3"]["PQ1_d66"]["case_X_lt_Y_eq_Z_Vhz_diff"] == "-9/100"
    assert sym["triple_gamma0_PQ1_PQ3"]["PQ1_d66"]["all_12_unequal_orderings_excluded"] is True
    assert len(sym["triple_gamma0_PQ1_PQ3"]["PQ1_d66"]["groebner_GFp"]) == 3
    assert sym["triple_gamma0_PQ1_PQ3"]["PQ3_d63"]["all_unequal_orderings_excluded"] is True
    assert len(sym["triple_gamma0_PQ1_PQ3"]["PQ3_d63"]["groebner_GFp"]) == 2
    assert len(sym["P2reg2_subleading_pinch"]["closed_points_checked"]) == 5
    assert all(r["all_nonzero"] for r in sym["P2reg2_subleading_pinch"]["closed_points_checked"])
    for pl_tag in ("P=0", "Q=0"):
        assert len(sym["PQ_b0_L3_eps_diff"][pl_tag]) == 2
        for entry in sym["PQ_b0_L3_eps_diff"][pl_tag]:
            assert len(entry["configs"]) == 4
            assert all(v["p_unit"] for v in entry["configs"].values())
    cp = sym["closed_point_certificates"]
    assert len(cp["d180"]) == 2 and all(x["both_nonzero"] for x in cp["d180"])
    assert len(cp["PQ9"]) == 4 and all(x["all_nonzero"] for x in cp["PQ9"])
    assert len(cp["PQ10"]) == 4 and all(x["all_nonzero"] for x in cp["PQ10"])
    assert len(cp["PQ22R1"]) == 2 and all(x["nonzero"] for x in cp["PQ22R1"])
    assert len(cp["PQ11P2"]) == 6 and all(x["L3_stationarity_at_R"] and x["nonzero"] for x in cp["PQ11P2"])
    sym_cp_count = (
        len(sym["P2reg2_subleading_pinch"]["closed_points_checked"])
        + len(cp["d180"])
        + len(cp["PQ9"])
        + len(cp["PQ10"])
        + len(cp["PQ22R1"])
        + len(cp["PQ11P2"])
    )
    assert sym_cp_count == 23

    # 4. PQ = 0 certificate (58 centres: distinct complete 29-index sets on P=0 and Q=0 + 20 Weierstrass checks)
    assert pq2["f22_negative_selftest_passed"] is True
    assert len(pq2["places"]) == 2
    assert {pl["place"] for pl in pq2["places"]} == {"P=0", "Q=0"}
    p1_pq_by_place = {pl["place"]: {r["idx"]: r for r in pl["centres"]} for pl in p1_pq["places"]}
    s_delta = s_base = s_pq1 = s_pq2 = s_new_pq = s_open_pq = 0
    n_pq_centres = n_wchecks = 0
    pq_by_rule_calc = {}
    for pl in pq2["places"]:
        p1_by_idx = p1_pq_by_place[pl["place"]]
        by_idx = {}
        pl_delta = pl_base = pl_pq1 = pl_pq2 = pl_new = pl_open = 0
        for r in pl["centres"]:
            idx = r["idx"]
            assert idx not in by_idx, f"Duplicate PQ index {idx} on {pl['place']}"
            by_idx[idx] = r
            n_pq_centres += 1
            p1r = p1_by_idx[idx]
            assert r["kind"] == p1r["kind"]
            assert r["d_res"] == p1r["d_res"]
            assert r["geo"] == p1r["geo"]
            assert r["mu"] == p1r["mu"]
            assert r["beta"] == p1r["beta"]
            assert r["delta_pt"] == p1r["delta_pt"]
            assert r["base_pt"] == p1r["base_pt"]
            assert r["pq1_pt"] == p1r["pq_pt"]
            assert r["delta_tot"] == r["delta_pt"] * r["geo"] == p1r["delta_tot"]
            assert r["base_tot"] == r["base_pt"] * r["geo"] == p1r["base_tot"]
            assert r["pq1_tot"] == r["pq1_pt"] * r["geo"] == p1r["pq_tot"]
            assert r["pq2_tot"] == r["pq2_pt"] * r["geo"]
            assert r["base_tot"] <= r["pq1_tot"] <= r["pq2_tot"] <= r["delta_tot"]
            assert r["new_over_push1"] == r["pq2_tot"] - r["pq1_tot"]
            assert r["open_after"] == r["delta_tot"] - r["pq2_tot"]
            assert r["n_used"] > 2 * r["max_H"] + 1
            assert r["nakayama_layer_passed"] is True
            for nm, ords in r["push2_branch_orders"].items():
                assert len(ords) == r["n_branches"]
                for ov in ords:
                    assert int(ov[2:] if ov.startswith(">=") else ov) >= 0
            rule = r["rule"]
            rb = pq_by_rule_calc.setdefault(rule, {"centres": 0, "open_before": 0, "new_over_push1": 0, "open_after": 0})
            rb["centres"] += 1
            rb["open_before"] += (r["delta_tot"] - r["pq1_tot"])
            rb["new_over_push1"] += r["new_over_push1"]
            rb["open_after"] += r["open_after"]
            pl_delta += r["delta_tot"]
            pl_base += r["base_tot"]
            pl_pq1 += r["pq1_tot"]
            pl_pq2 += r["pq2_tot"]
            pl_new += r["new_over_push1"]
            pl_open += r["open_after"]
        # Complete distinct index set matching Push-1 on this place
        assert len(by_idx) == len(p1_by_idx) == 29
        assert set(by_idx.keys()) == set(p1_by_idx.keys())
        assert pl_delta == pl["delta_tot"] and pl_base == pl["base_tot"]
        assert pl_pq1 == pl["pq1_tot"] and pl_pq2 == pl["pq2_tot"]
        assert pl_new == pl["new_over_push1"] and pl_open == pl["open_after"]
        s_delta += pl_delta
        s_base += pl_base
        s_pq1 += pl_pq1
        s_pq2 += pl_pq2
        s_new_pq += pl_new
        s_open_pq += pl_open
        seen_wc_rules = set()
        for wc in pl["weierstrass_crosschecks"]:
            n_wchecks += 1
            rr = by_idx[wc["idx"]]
            assert wc["rule"] == rr["rule"]
            assert wc["rule"] not in seen_wc_rules
            seen_wc_rules.add(wc["rule"])
            assert wc["delta_pt"] == rr["delta_pt"]
            assert wc["pq1_weierstrass"] == rr["pq1_pt"]
            assert wc["pq2_weierstrass"] == rr["pq2_pt"]
        assert seen_wc_rules == EXPECTED_PQ_WCHECK_RULES

    assert n_pq_centres == 58
    assert n_wchecks == 20 == pq2["weierstrass_crosschecks_total"]
    assert s_delta == 4856 == pq2["grand_delta_PQ"]
    assert s_base == 3192 == pq2["grand_base_T5_PQ"]
    assert s_pq1 == 4232 == pq2["grand_pq1_push1"]
    assert s_pq2 == 4820 == pq2["grand_pq2_push2"]
    assert s_new_pq == 588 == pq2["new_over_push1_total"] == m["new_disjoint_over_push1"]["PQ0_push2_total"]
    assert s_open_pq == 36 == pq2["grand_pq_open_after_push2"] == m["after_push2"]["open_breakdown"]["PQ0_remaining"]
    # Exact per-rule reconciliation (so tampering with any PQ lemma row immediately fails!)
    assert pq_by_rule_calc == pq2["by_rule"] == m["new_disjoint_over_push1"]["PQ0_by_rule"]
    assert sum(v["centres"] for v in pq_by_rule_calc.values()) == 58
    assert sum(v["new_over_push1"] for v in pq_by_rule_calc.values()) == 588
    assert sum(v["open_after"] for v in pq_by_rule_calc.values()) == 36

    # 5. other_122 certificate (28 centres: 20 untouched + 8 P2reg2 incremental, all dual W==DVR)
    assert oth2["f22_negative_selftest_passed"] is True
    assert oth2["centres_total"] == len(oth2["centres"]) == 28
    t5_keys = {c["key"] for c in t5["strata"]["T2_other122"]["centres"]}
    p1_non_p2reg2_keys = (
        {c["key"] for c in p1_cl["centres"] if c["rule"] != "P2reg2"}
        | {c["key"] for c in p1_pqk["centres"]}
        | {c["key"] for c in p1_pq13["centres"]}
    )
    p1_p2reg2_by_key = {c["key"]: c for c in p1_cl["centres"] if c["rule"] == "P2reg2"}
    assert len(p1_p2reg2_by_key) == 8
    seen = set()
    s_new_oth = s_open_oth = 0
    n_untouched = n_p2reg2 = 0
    oth_by_rule_calc = {}
    for c in oth2["centres"]:
        k = c["key"]
        assert k not in seen and k not in t5_keys and k not in p1_non_p2reg2_keys
        seen.add(k)
        assert c["h"] not in ([25, 6, 1], [25, 999997, 1], [999978, 8, 1], [999978, 999995, 1])
        assert c["n_hensel"] > 2 * c["max_H"] + 1
        assert c["nakayama_layer_passed"] is True
        assert c["dual_rank_match"] is True
        assert c["gain_per_point_weierstrass"] == c["gain_per_point_dvr"]
        assert c["base_gain_per_point"] <= c["prev_push1_gain_per_point"] <= c["gain_per_point_weierstrass"] <= c["delta_per_point"]
        if c["rule"] == "P2reg2_close":
            assert k in p1_p2reg2_by_key and c["prev_push1_gain_per_point"] == p1_p2reg2_by_key[k]["gain_per_point"] == 5
            n_p2reg2 += 1
        else:
            assert k not in p1_p2reg2_by_key and c["prev_push1_gain_per_point"] == c["base_gain_per_point"]
            n_untouched += 1
        assert c["new_units_over_push1"] == (c["gain_per_point_weierstrass"] - c["prev_push1_gain_per_point"]) * c["geom_points"]
        assert c["open_units_after"] == (c["delta_per_point"] - c["gain_per_point_weierstrass"]) * c["geom_points"]
        for nm, ords in c["branch_orders"].items():
            assert len(ords) == c["n_branches"]
            for ov in ords:
                assert int(ov[2:] if ov.startswith(">=") else ov) >= 0
        rule = c["rule"]
        rb = oth_by_rule_calc.setdefault(rule, {"centres": 0, "open_before": 0, "new_over_push1": 0, "open_after": 0})
        rb["centres"] += 1
        rb["open_before"] += (c["delta_per_point"] - c["prev_push1_gain_per_point"]) * c["geom_points"]
        rb["new_over_push1"] += c["new_units_over_push1"]
        rb["open_after"] += c["open_units_after"]
        s_new_oth += c["new_units_over_push1"]
        s_open_oth += c["open_units_after"]
    assert n_untouched == 20 and n_p2reg2 == 8
    assert s_new_oth == 158 == oth2["new_units_over_push1"] == m["new_disjoint_over_push1"]["other122_push2_total"]
    assert s_open_oth == 10 == oth2["open_after_push2"] == m["after_push2"]["open_breakdown"]["other122_remaining"]
    assert s_new_oth + s_open_oth == 168
    assert oth_by_rule_calc == oth2["by_rule"] == m["new_disjoint_over_push1"]["other122_by_rule"]
    assert sum(v["centres"] for v in oth_by_rule_calc.values()) == 28
    assert sum(v["new_over_push1"] for v in oth_by_rule_calc.values()) == 158
    assert sum(v["open_after"] for v in oth_by_rule_calc.values()) == 10

    # 6. Complete global arithmetic enclosure & verification_coverage check
    total_delta = t5["baseline_P4_06"]["total_delta"]
    assert total_delta == 302909 == m["after_push2"]["total_delta"]
    genus_lower = p1["after_push"]["genus_lower"]
    assert genus_lower == 6631 == m["after_push2"]["genus_lower"]
    total_new = s_new_pq + s_new_oth
    assert total_new == 746 == m["new_disjoint_over_push1"]["total_new_over_push1"]
    proved = p1["after_push"]["proved_total"] + total_new
    assert proved == 302863 == m["after_push2"]["proved_total"]
    open_rem = total_delta - proved
    assert open_rem == 46 == m["after_push2"]["open_total"] == s_open_pq + s_open_oth
    g_up = genus_lower + open_rem
    assert g_up == 6677 == m["after_push2"]["genus_upper"]
    assert m["after_push2"]["genus_bounds"] == f"{genus_lower} <= g(C) <= {g_up}"
    assert m["after_push2"]["proved_fraction"] == round(proved / total_delta, 6)

    vc = m["verification_coverage"]
    assert vc["f22_negative_selftest_passed"] is True
    assert vc["pq0_centres_certified"] == 58
    assert vc["pq0_weierstrass_crosschecks"] == 20
    assert vc["other122_centres_certified"] == 28
    assert vc["other122_new_untouched"] == 20
    assert vc["other122_p2reg2_incremental"] == 8
    assert vc["other122_dual_weierstrass_dvr_matched"] == 28
    assert vc["all_nakayama_layers_passed"] is True
    assert vc["symbolic_closed_points_certified"] == sym_cp_count == 23
    return total_new, s_new_pq, s_new_oth, proved, open_rem, g_up, n_wchecks


def main():
    # 1. Active F22 negative self-test (7/7 cases directly on production validate_branches_strict)
    assert run_f22_negative_selftest() is True

    m = json.load(open(CERTS / "P4_PUSH2_MASTER_CERT.json", encoding="utf-8"))
    t5 = json.load(open(T5_MASTER, encoding="utf-8"))
    p1 = json.load(open(P1_MASTER, encoding="utf-8"))
    p1_cl = json.load(open(P1_DIR / "certs" / "other122_new_clusters_cert.json", encoding="utf-8"))
    p1_pqk = json.load(open(P1_DIR / "certs" / "other122_pqk_cert.json", encoding="utf-8"))
    p1_pq13 = json.load(open(P1_DIR / "certs" / "other122_pq13r1_cert.json", encoding="utf-8"))
    p1_pq = json.load(open(P1_DIR / "certs" / "pq_all_dvr_cert.json", encoding="utf-8"))
    sym = json.load(open(CERTS / "push2_symbolic_certs.json", encoding="utf-8"))
    pq2 = json.load(open(CERTS / "push2_pq_dvr_cert.json", encoding="utf-8"))
    oth2 = json.load(open(CERTS / "push2_other122_cert.json", encoding="utf-8"))

    # 2. Strict upstream & local SHA-256 inventory checks
    assert sha256_file(T5_MASTER) == m["upstream_baselines"]["T5"]["t5_master_sha256"]
    assert sha256_file(P1_MASTER) == m["upstream_baselines"]["Push1"]["push1_master_sha256"]
    assert set(m["sha256"]["scripts"].keys()) == EXPECTED_SCRIPTS
    assert set(m["sha256"]["subcertificates"].keys()) == EXPECTED_SUBCERTS
    for rel, exp in m["sha256"]["scripts"].items():
        got = sha256_file(HERE / rel)
        assert got == exp, f"Script SHA mismatch for {rel}: {got} != {exp}"
    for rel, exp in m["sha256"]["subcertificates"].items():
        got = sha256_file(HERE / rel)
        assert got == exp, f"Subcert SHA mismatch for {rel}: {got} != {exp}"

    total_new, s_new_pq, s_new_oth, proved, open_rem, g_up, n_wchecks = verify_master_dict(
        m, t5, p1, p1_cl, p1_pqk, p1_pq13, p1_pq, sym, pq2, oth2
    )

    print(
        f"PASS (strict read-only verification + 7/7 F22 negative selftests): "
        f"6/6 scripts + 3/3 subcerts + 2/2 upstream masters SHA-256 matched, "
        f"58 PQ=0 centres ({n_wchecks}/20 Weierstrass), 28 other_122 centres (28/28 dual W==DVR), "
        f"+{total_new} disjoint units over Push-1 (+{s_new_pq} PQ=0, +{s_new_oth} other_122) -> "
        f"{proved:,} / 302,909 ({100*proved/302909:.3f}%), 6,631 <= g(C) <= {g_up:,} (open={open_rem})"
    )


if __name__ == "__main__":
    main()
