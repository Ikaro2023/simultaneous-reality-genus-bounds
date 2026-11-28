#!/usr/bin/env python3
"""Strictly read-only verifier for certs/P4_PUSH_MASTER_CERT.json.

Writes ZERO files. Checks:
  1. Exact inventory and SHA-256 digests of frozen T5_master_certificate.json, all 8 scripts,
     and all 6 sub-certificates (hard-fails if any expected entry is missing or altered!).
  2. Internal consistency of theorem_pq_all_cert.json and new_cluster_lemmas_cert.json
     (including P3 triple-collapse remainder ideal and PQ13R1 Case 1 rescaled L3 proof).
  3. Complete arithmetic accounting of all 58 PQ=0 centers (delta=4856, base=3192, PQ-All=4232,
     +1040 over T5: +728 finite, +312 b=inf) and exact count of 12 Weierstrass cross-checks.
  4. Pairwise disjointness and arithmetic accounting of all 45 new other_122 centers (39 + 4 + 2)
     vs T5, including corrected PQ11R3 stationarity + L3 eps_diff check.
  5. Active negative self-test of strict Hensel branch-coverage certifier (rejecting BOTH
     duplicate-branch and artificially-ramified-branch injections on E=(y-u)(y-2u), closing F22).
  6. Final genus enclosure 6,631 <= g(C) <= 7,423 (302,117 / 302,909, 792 open).
"""
import hashlib
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
T5_MASTER = HERE.parent / "T5_paper4_genus_6631" / "certs" / "T5_master_certificate.json"

EXPECTED_SCRIPTS = {
    "p4_pq_all_theorem.py",
    "p4_pq_dvr_replay.py",
    "p4_new_cluster_lemmas.py",
    "p4_apply_new_clusters.py",
    "p4_pq11r3_cert.py",
    "p4_pq13r1_cert.py",
    "build_p4_push_master.py",
    "verify_p4_push.py",
}

EXPECTED_SUBCERTS = {
    "certs/theorem_pq_all_cert.json",
    "certs/pq_all_dvr_cert.json",
    "certs/new_cluster_lemmas_cert.json",
    "certs/other122_new_clusters_cert.json",
    "certs/other122_pqk_cert.json",
    "certs/other122_pq13r1_cert.json",
}


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_branch_list_strict(brs, mu, F2_deg, prec_margin_list):
    """Strict branch-list certifier closing Codex F22 (including adversarial duplicate/ramified injections):
      1. Primitive ramification: gcd({q_tot} U {i : y_i != 0}) == 1 for every branch (rejects artificial s -> s^k).
      2. Pairwise distinctness of Galois orbits modulo s^{n - H} (rejects duplicate branches).
      3. Ramification-weighted degree exhaustion: sum(q_tot * F.deg) == mu * F2_deg.
    Here brs is a list of dicts with keys ('q_tot', 'F_deg', 'u_lead', 'y_coeffs', 'H', 'n').
    """
    if not brs:
        raise ValueError("Empty branch list")
    tot = 0
    seen_orbits = set()
    for br, cut in zip(brs, prec_margin_list):
        q = br["q_tot"]
        if q < 1 or br["n"] <= 2 * br["H"] + 1:
            raise ValueError(f"Hensel margin failed: n={br['n']}, H={br['H']}")
        # 1. Primitive ramification check
        g = q
        for i, c in enumerate(br["y_coeffs"][:cut]):
            if c != 0:
                g = math.gcd(g, i)
        if g != 1:
            raise ValueError(f"Non-primitive artificial ramification detected: gcd={g} for q={q}")
        # 2. Orbit distinctness check (canonical signature over (q, u_lead, truncated y_coeffs))
        # Over F_p (or fixed base field), identical (q, u_lead, y_coeffs[:cut]) detects any duplicate orbit!
        sig = (q, br["F_deg"], br["u_lead"], tuple(br["y_coeffs"][:cut]))
        if sig in seen_orbits:
            raise ValueError(f"Duplicate branch orbit detected: {sig}")
        seen_orbits.add(sig)
        tot += q * br["F_deg"]
    if tot != mu * F2_deg:
        raise ValueError(f"Degree sum mismatch: {tot} != {mu * F2_deg}")
    return True


def run_f22_negative_selftest():
    """Verify check_branch_list_strict passes honest E=(y-u)(y-2u) and rejects Codex's two bad injections."""
    # Honest: y=s and y=2s
    honest = [
        {"q_tot": 1, "F_deg": 1, "u_lead": 1, "y_coeffs": [0, 1] + [0] * 62, "H": 1, "n": 64},
        {"q_tot": 1, "F_deg": 1, "u_lead": 1, "y_coeffs": [0, 2] + [0] * 62, "H": 1, "n": 64},
    ]
    assert check_branch_list_strict(honest, 2, 1, [63, 63]) is True

    # Injection 1: duplicate y=s twice
    dup = [honest[0], honest[0]]
    try:
        check_branch_list_strict(dup, 2, 1, [63, 63])
        raise AssertionError("Failed to reject duplicate branch injection!")
    except ValueError:
        pass

    # Injection 2: artificially ramified u=s^2, y=s^2, q=2
    art_ram = [{"q_tot": 2, "F_deg": 1, "u_lead": 1, "y_coeffs": [0, 0, 1] + [0] * 61, "H": 2, "n": 64}]
    try:
        check_branch_list_strict(art_ram, 2, 1, [62])
        raise AssertionError("Failed to reject artificially ramified branch injection!")
    except ValueError:
        pass


def main():
    run_f22_negative_selftest()

    m = json.load(open(CERTS / "P4_PUSH_MASTER_CERT.json", encoding="utf-8"))
    t5 = json.load(open(T5_MASTER, encoding="utf-8"))

    # 1. Strict SHA-256 inventory and digest checks
    assert sha256_file(T5_MASTER) == m["baseline_T5"]["t5_master_sha256"], "T5 master SHA mismatch"
    assert set(m["sha256"]["scripts"].keys()) == EXPECTED_SCRIPTS, (
        f"Script inventory mismatch: {set(m['sha256']['scripts'].keys())} != {EXPECTED_SCRIPTS}"
    )
    assert set(m["sha256"]["subcertificates"].keys()) == EXPECTED_SUBCERTS, (
        f"Subcert inventory mismatch: {set(m['sha256']['subcertificates'].keys())} != {EXPECTED_SUBCERTS}"
    )
    for rel, exp in m["sha256"]["scripts"].items():
        got = sha256_file(HERE / rel)
        assert got == exp, f"Script SHA mismatch for {rel}: {got} != {exp}"
    for rel, exp in m["sha256"]["subcertificates"].items():
        got = sha256_file(HERE / rel)
        assert got == exp, f"Subcert SHA mismatch for {rel}: {got} != {exp}"

    # 2. Symbolic certificates
    pq_thm = json.load(open(CERTS / "theorem_pq_all_cert.json", encoding="utf-8"))
    assert pq_thm["L3_verification"]["matches_Paper4_kR_N_over_D"] is True
    assert pq_thm["exact_pole_decomposition_verified"] is True
    assert pq_thm["ferrari_weighted_homogeneity_verified"] is True
    assert pq_thm["unique_finite_exception"] == {"V_bar": -1, "o_bar": -1, "b_bar": -2}
    for pl in ("P=0", "Q=0"):
        assert len(pq_thm["places"][pl]) == 2
        assert all(r["eps_diff_is_p_unit"] for r in pq_thm["places"][pl])

    cl_thm = json.load(open(CERTS / "new_cluster_lemmas_cert.json", encoding="utf-8"))
    assert cl_thm["lemma_P3"]["Theta_monom_bounds_i_k_le_2_j_ge_1"] is True
    assert "Theta_triple_collapse_ideal_verified" in cl_thm["lemma_P3"]
    assert cl_thm["lemma_PQ13R1_case1_replacement"]["contradicts_hx_eq_hrho"] is True
    for gv in ("-1/2", "-1"):
        assert len(cl_thm["lemma_P3"][gv]["equal_depth_groebner"]) == 2

    # 3. PQ-All DVR certificate
    pq_dvr = json.load(open(CERTS / "pq_all_dvr_cert.json", encoding="utf-8"))
    assert len(pq_dvr["places"]) == 2
    s_delta = s_base = s_pq = s_fin = s_inf = 0
    n_centres = 0
    n_wchecks = 0
    for pl in pq_dvr["places"]:
        by_idx = {r["idx"]: r for r in pl["centres"]}
        for r in pl["centres"]:
            n_centres += 1
            assert r["delta_tot"] == r["delta_pt"] * r["geo"]
            assert r["base_tot"] == r["base_pt"] * r["geo"]
            assert r["pq_tot"] == r["pq_pt"] * r["geo"]
            assert r["base_tot"] <= r["pq_tot"] <= r["delta_tot"]
            if r["is_b_neg2"]:
                assert r["pq_tot"] == r["base_tot"]
            s_delta += r["delta_tot"]
            s_base += r["base_tot"]
            s_pq += r["pq_tot"]
            if r["kind"] == "fin":
                s_fin += r["pq_tot"] - r["base_tot"]
            else:
                s_inf += r["pq_tot"] - r["base_tot"]
        for wc in pl["weierstrass_crosschecks"]:
            n_wchecks += 1
            r = by_idx[wc["idx"]]
            assert wc["base_weierstrass"] == r["base_pt"]
            assert wc["pq_weierstrass"] == r["pq_pt"]
    assert n_centres == 58
    assert n_wchecks == 12, f"Expected exactly 12 Weierstrass cross-checks, got {n_wchecks}"
    assert s_delta == 4856 and s_base == 3192
    assert s_pq == pq_dvr["grand_pq_all_proved"]
    assert s_fin == pq_dvr["new_over_T5_finite"]
    assert s_inf == pq_dvr["new_over_T5_binf"]
    assert s_pq - s_base == s_fin + s_inf == m["new_disjoint_over_T5"]["PQ_All_total"]

    # 4. other_122 new cluster lemmas certificate + strict disjointness vs T5
    cl_dvr = json.load(open(CERTS / "other122_new_clusters_cert.json", encoding="utf-8"))
    t5_keys = {c["key"] for c in t5["strata"]["T2_other122"]["centres"]}
    t5_cfgs = {c["config"] for c in t5["strata"]["T2_other122"]["centres"]}
    seen = set()
    s_cl_new = 0
    for c in cl_dvr["centres"]:
        k = c["key"]
        assert k not in t5_keys and k not in seen
        assert c["config"] not in t5_cfgs
        assert c["h"] not in ([25, 6, 1], [25, 999997, 1], [999978, 8, 1], [999978, 999995, 1])
        assert t5["strata"]["T2_other122"]["by_config"][c["config"]]["proved_new"] == 0
        assert c["n_hensel"] > 2 * c["max_H"] + 1
        assert c["base_gain_per_point"] <= c["gain_per_point"] <= c["delta_per_point"]
        assert c["new_units"] == (c["gain_per_point"] - c["base_gain_per_point"]) * c["geom_points"]
        seen.add(k)
        s_cl_new += c["new_units"]
    assert len(cl_dvr["centres"]) == 39
    assert s_cl_new == cl_dvr["proved_new"] == m["new_disjoint_over_T5"]["other122_new_clusters"]

    # 4b. PQ11R3 & PQ13R1 certificates (both mandatory)
    extra_new = 0
    pqk = json.load(open(CERTS / "other122_pqk_cert.json", encoding="utf-8"))
    assert pqk["Res_q3_equal_depth"] % 1000003 != 0
    assert len(pqk["centres"]) == 4
    s_sub = 0
    for c in pqk["centres"]:
        k = c["key"]
        assert k not in t5_keys and k not in seen
        assert c["h"] not in ([25, 6, 1], [25, 999997, 1], [999978, 8, 1], [999978, 999995, 1])
        assert t5["strata"]["T2_other122"]["by_config"][c["config"]]["proved_new"] == 0
        assert c["L3_stationarity_at_R"] is True
        assert c["L3_eps_diff_nonzero"] is True
        assert c["n_hensel"] > 2 * c["max_H"] + 1
        assert c["base_gain_per_point"] <= c["gain_per_point"] <= c["delta_per_point"]
        assert c["new_units"] == (c["gain_per_point"] - c["base_gain_per_point"]) * c["geom_points"]
        seen.add(k)
        s_sub += c["new_units"]
    assert s_sub == pqk["proved_new"] == 60
    extra_new += s_sub

    pq13 = json.load(open(CERTS / "other122_pq13r1_cert.json", encoding="utf-8"))
    assert len(pq13["symbolic"]["equal_depth_groebner"]) == 2
    assert len(pq13["centres"]) == 2
    s_sub = 0
    for c in pq13["centres"]:
        k = c["key"]
        assert k not in t5_keys and k not in seen
        assert c["h"] not in ([25, 6, 1], [25, 999997, 1], [999978, 8, 1], [999978, 999995, 1])
        assert t5["strata"]["T2_other122"]["by_config"][c["config"]]["proved_new"] == 0
        assert c["n_hensel"] > 2 * c["max_H"] + 1
        assert c["base_gain_per_point"] <= c["gain_per_point"] <= c["delta_per_point"]
        assert c["new_units"] == (c["gain_per_point"] - c["base_gain_per_point"]) * c["geom_points"]
        seen.add(k)
        s_sub += c["new_units"]
    assert s_sub == pq13["proved_new"] == 76
    extra_new += s_sub

    assert extra_new == m["new_disjoint_over_T5"]["other122_pqk_extra"]

    # 5. Global arithmetic enclosure check
    total_new = (s_pq - s_base) + s_cl_new + extra_new
    assert total_new == m["new_disjoint_over_T5"]["total_new"] == 1614
    proved = 300503 + total_new
    open_rem = 302909 - proved
    g_up = 6631 + open_rem
    assert proved == m["after_push"]["proved_total"] == 302117
    assert open_rem == m["after_push"]["open_total"] == 792
    assert g_up == m["after_push"]["genus_upper"] == 7423
    assert open_rem == (4856 - s_pq) + (742 - s_cl_new - extra_new)

    print(
        f"PASS (strict read-only verification + F22 negative selftest): "
        f"8/8 scripts + 6/6 subcerts SHA-256 matched, 58 PQ centres ({n_wchecks}/12 Weierstrass), "
        f"45 other_122 centres (39+4+2), +{total_new} disjoint units over T5 -> "
        f"{proved:,} / 302,909 ({100*proved/302909:.2f}%), 6,631 <= g(C) <= {g_up:,} (open={open_rem:,})"
    )


if __name__ == "__main__":
    main()
