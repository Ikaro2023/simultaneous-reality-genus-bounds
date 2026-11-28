#!/usr/bin/env python3
"""Strictly read-only verifier for certs/P4_PUSH3_MASTER_CERT.json.

Writes ZERO files. Checks:
  1. Active adversarial F22 negative self-test directly on production `validate_branches_strict`
     (8 cases: honest control, exact duplicate, artificial ramification, missing branch,
     insufficient Hensel margin, Codex Push-2 uniformizer-rescaling spoofing (y^2-u)(y^2-4u)
     with (s^2, s) vs (s^2, -s) + positive companion (s^2, 2s), artificial residue-field
     inflation, and Codex Push-3 B1 uncentred nonroot injection y1 = 1+s, y2 = 1+2s).
  2. Exact inventory and SHA-256 digests of frozen T5, Push-1, and Push-2 master certificates,
     BOTH consumed Push-2 sub-ledgers (`push2_pq_dvr_cert.json`, `push2_other122_cert.json`)
     authenticated against Push-2's master, ALL 7 Push-3 scripts, ALL 4 Push-3 sub-certificates,
     and embedded `script_sha256` / `sym_cert_sha256` digests.
  3. Semantic consistency checks on `push3_stream1_sym.json` (including independent SymPy parsing
     of `diff_Qi`, exact `p`-unit norm verification, and exact signed `F_p[rho]` reduction check
     — never trusting Boolean flags alone) and `push3_stream2_sym.json` (including full-cofactor
     rescaled L3 string and independent `p`-unit norm verification of all Q(i) certificates).
     (Full symbolic & FLINT replay is performed by running the 4 producer scripts.)
  4. Exact 1-to-1 reconciliation against ALL 8 open centres left by Push-2 (2 PQ22R1 + 2 PQ-11
     + 2 PQ-inf + 2 PQ-b0 = 46 open units): exact generator sets, exact non-empty precision
     surplus key sets, exact plane/ambient/Nakayama dimension identities, dual Weierstrass==DVR
     on PQ22R1 (`61 == 61`), dual closure on PQ-11 (`720 == 720`), Ferrari cubic residual zero
     on all 62 Stream 2 branches, and nonnegative pole-free branch orders.
  5. Complete recomputation & pinning of `P4_PUSH3_MASTER_CERT.json`, including serialized
     `genus_bounds`, `proved_total == 302909`, `open_total == 0`, `genus_exact == 6631`, and
     all `verification_coverage` counters.
  6. Active 8/8 in-memory tamper-mutation controls (verifying tampering immediately fails).
"""
import copy
import hashlib
import json
import sys
from pathlib import Path
import sympy as sp
from flint import fq_default_ctx, fmpz_mod_poly_ctx

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
sys.path.insert(0, str(HERE))

from p4_push3_common import run_f22_negative_selftest

PRIME = 1000003
T5_MASTER = HERE.parent / "T5_paper4_genus_6631" / "certs" / "T5_master_certificate.json"
P1_MASTER = HERE.parent / "p4_genus_push_20261128" / "certs" / "P4_PUSH_MASTER_CERT.json"
P2_DIR = HERE.parent / "p4_genus_push2_20261128"
P2_MASTER = P2_DIR / "certs" / "P4_PUSH2_MASTER_CERT.json"
P2_PQ_PATH = P2_DIR / "certs" / "push2_pq_dvr_cert.json"
P2_OTH_PATH = P2_DIR / "certs" / "push2_other122_cert.json"

EXPECTED_SCRIPTS = {
    "p4_push3_common.py",
    "p4_push3_stream1_sym.py",
    "p4_push3_stream1_cert.py",
    "p4_push3_stream2_sym.py",
    "p4_push3_stream2_cert.py",
    "build_p4_push3_master.py",
    "verify_p4_push3.py",
}

EXPECTED_SUBCERTS = {
    "certs/push3_stream1_sym.json",
    "certs/push3_stream1_cert.json",
    "certs/push3_stream2_sym.json",
    "certs/push3_stream2_cert.json",
}

EXPECTED_NEW_GENS = {
    "PQ22R1_close": ["V^2/Dc", "a1^4/Dc", "V*Fd*t_in^2/Dc"],
    "PQ-11_close": ["grb1*V/(gR0*Dc)", "grb1*w/pi"],
    "PQ-inf": ["pi/w"],
    "PQ-b0": ["pi*thR", "Dc/(pi+Dc^2)", "grb1/(Fd+grb1^2)"],
}

EXPECTED_GENUS_BOUNDS = "g(C) = 6631 (6631 <= g(C) <= 6631; assuming Paper 4 Global Inputs G1-G3)"


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _assert_p_unit_rat_str(s: str):
    v = sp.Rational(s)
    num, den = sp.fraction(v)
    assert int(num) != 0 and int(num) % PRIME != 0 and int(den) % PRIME != 0, f"Not a p-unit: {s}"
    return v


def _assert_qi_record_punit(rec: dict):
    assert rec["p_unit"] is True
    nrm = _assert_p_unit_rat_str(rec["norm"])
    val = sp.expand(sp.sympify(rec["value"]))
    re_v = sp.Rational(sp.re(val))
    im_v = sp.Rational(sp.im(val))
    assert re_v * re_v + im_v * im_v == nrm, f"Norm mismatch: {val} vs {nrm}"


def verify_master_dict(m, t5, p1, p2, p2_pq, p2_oth, s1_sym, s1_cert, s2_sym, s2_cert):
    """Pure in-memory semantic verifier of Push-3 master + subcertificates (used by main() & tamper tests)."""
    assert m["prime"] == PRIME

    # 1. Upstream baseline pinning
    assert t5["proved_after"] == 300503
    assert t5["baseline_P4_06"]["total_delta"] == 302909
    assert p1["after_push"]["proved_total"] == 302117
    assert p1["after_push"]["open_total"] == 792
    assert p2["after_push2"]["proved_total"] == 302863
    assert p2["after_push2"]["open_total"] == 46
    assert p2["after_push2"]["genus_lower"] == 6631
    assert p2["after_push2"]["genus_upper"] == 6677
    assert m["upstream_baselines"]["T5"]["proved"] == 300503
    assert m["upstream_baselines"]["T5"]["open"] == 2406
    assert m["upstream_baselines"]["Push1"]["proved"] == 302117
    assert m["upstream_baselines"]["Push1"]["open"] == 792
    assert m["upstream_baselines"]["Push2"]["proved"] == 302863
    assert m["upstream_baselines"]["Push2"]["open"] == 46
    assert m["upstream_baselines"]["Push2"]["push2_pq_dvr_sha256"] == p2["sha256"]["subcertificates"]["certs/push2_pq_dvr_cert.json"]
    assert m["upstream_baselines"]["Push2"]["push2_other122_sha256"] == p2["sha256"]["subcertificates"]["certs/push2_other122_cert.json"]

    # Embedded script_sha256 & sym_cert_sha256 reconciliation
    assert s1_sym["script_sha256"] == m["sha256"]["scripts"]["p4_push3_stream1_sym.py"]
    assert s1_cert["script_sha256"] == m["sha256"]["scripts"]["p4_push3_stream1_cert.py"]
    assert s1_cert["sym_cert_sha256"] == m["sha256"]["subcertificates"]["certs/push3_stream1_sym.json"]
    assert s2_sym["script_sha256"] == m["sha256"]["scripts"]["p4_push3_stream2_sym.py"]
    assert s2_cert["script_sha256"] == m["sha256"]["scripts"]["p4_push3_stream2_cert.py"]

    # 2. Stream 1 symbolic certificate checks (recompute exact Q(i) norm & signed F_p reduction!)
    assert s1_sym["f22_negative_selftest_passed"] is True
    tt = s1_sym["PQ22_tight_tight_symbolic"]
    assert tt["A_0t_exact"] == "1/4 - t^2/6"
    assert tt["D_0t_exact"] == "(3*t^2 - 5)/24"
    assert tt["A_and_D_even_in_t"] is True
    assert tt["I1_0_exact"] == "6*a0 - 4*B1/B0"
    assert tt["I1_independent_of_B2_B3_a1_a2"] is True
    assert tt["ring_of_validity"].startswith("O_v[x0, t]_{(m_v, x0, t)}")
    assert len(s1_sym["PQ22_tight_tight_closed_points"]) == 2
    mod_ctx = fmpz_mod_poly_ctx(PRIME)
    for rec in s1_sym["PQ22_tight_tight_closed_points"]:
        assert rec["matches_Q_reduction"] is True
        assert rec["nonzero_mod_p"] is True
        diff_q = sp.expand(sp.sympify(rec["diff_Qi"]))
        assert sp.re(diff_q) == 0
        im_q = sp.Rational(sp.im(diff_q))
        nrm = _assert_p_unit_rat_str(rec["diff_Qi_norm"])
        assert im_q * im_q == nrm
        s6_int = 6 if rec["vanishing"] == "P" else (PRIME - 6)
        K2 = fq_default_ctx(PRIME, 2, "rho", modulus=mod_ctx([25, s6_int, 1]))
        rho = K2.gen()
        I_k2 = (rho + K2(s6_int) / K2(2)) / K2(4)
        im_n, im_d = sp.fraction(im_q)
        diff_fp_calc = (K2(int(im_n) % PRIME) / K2(int(im_d) % PRIME)) * I_k2
        assert not diff_fp_calc.is_zero()
        assert str(diff_fp_calc) == rec["diff_Fp"], f"Signed F_p reduction mismatch: {diff_fp_calc} != {rec['diff_Fp']}"
    assert s1_sym["valuation_tables"]["PQ11_new_2_all_nonnegative"] is True
    assert s1_sym["valuation_tables"]["PQ22R1_19_generators_all_nonnegative"] is True
    for gname, row in s1_sym["valuation_tables"]["PQ11_new_2_bounds"].items():
        assert set(row.keys()) == {"1a", "1b", "2a", "2b-i", "2b-ii"}
        assert all(sp.Rational(v) >= 0 for v in row.values())
    for gname, row in s1_sym["valuation_tables"]["PQ22R1_new_3_bounds"].items():
        assert set(row.keys()) == {"within_pole", "cross_equal_sep", "cross_unequal_14", "cross_unequal_12"}
        assert all(sp.Rational(v) >= 0 for v in row.values())

    # 3. Stream 2 symbolic certificate checks (independently validate p-unit norms & identities!)
    assert s2_sym["f22_negative_selftest_passed"] is True
    ui = s2_sym["universal_local_identities"]
    assert ui["mobius_invariance_h_at_inf"] is True
    assert ui["f4_over_pi_equals_R_minus_25_O_R_lam_inf"] is True
    assert ui["ferrari_cubic_and_cross_pair_deriv_identity"] is True
    assert ui["psi_inf_0_at_b0"] == "25"
    assert ui["rescaled_L3_double_pole"].startswith("1/(12*lam) + 1 + (x, lam)*O_v")
    for pl_tag in ("P=0", "Q=0"):
        assert len(s2_sym["PQ_inf_exact_Qi_certs"][pl_tag]) == 2
        for rec in s2_sym["PQ_inf_exact_Qi_certs"][pl_tag]:
            for fld in ("B_rho_0", "P_at_r1", "Q_at_r1", "dphi_at_r1", "lead_coeff_Ft_w0", "psi_at_25", "psi_at_rhobar", "r1_ne_0", "r1_ne_25"):
                _assert_qi_record_punit(rec[fld])
        assert len(s2_sym["PQ_b0_exact_Qi_certs"][pl_tag]) == 2
        for rec in s2_sym["PQ_b0_exact_Qi_certs"][pl_tag]:
            assert rec["opi_drops_out_identically"] is True
            _assert_qi_record_punit(rec["L_w_at_25_constant"])
            regs = rec["regimes"]
            assert set(regs.keys()) == {"0^1", "R(rho)^1", "inf^1", "opp1^2", "opp2^2", "rhobar^1"}
            for rn in ("0^1", "R(rho)^1", "inf^1", "opp1^2", "opp2^2"):
                roots = regs[rn]["Fd_plus_grb1_sq_all_tau_roots"]
                assert len(roots) == (3 if rn in ("0^1", "R(rho)^1", "inf^1") else 2)
                for x in roots:
                    _assert_qi_record_punit(x)
            for rn in ("0^1", "R(rho)^1", "inf^1"):
                _assert_qi_record_punit(regs[rn]["Dc"])

    # 4. Exact 1-to-1 reconciliation against Push-2's 2 open other_122 centres (PQ22R1)
    assert s1_cert["f22_negative_selftest_passed"] is True
    p2_open_oth = {c["key"]: c for c in p2_oth["centres"] if c["open_units_after"] > 0}
    assert len(p2_open_oth) == 2
    seen_oth = set()
    oth_new = 0
    total_branches = 0
    by_rule_calc = {}
    for c in s1_cert["PQ22R1_centres"]:
        k = c["key"]
        assert k in p2_open_oth and k not in seen_oth
        seen_oth.add(k)
        p2c = p2_open_oth[k]
        assert c["rule"] == "PQ22R1_close"
        assert c["push3_new_generators"] == EXPECTED_NEW_GENS["PQ22R1_close"]
        assert c["h"] == p2c["h"] and c["mu"] == p2c["mu"] and c["geom_points"] == p2c["geom_points"] == 1
        assert c["delta_per_point"] == p2c["delta_per_point"] == 61
        assert c["plane_dim"] == c["delta_per_point"] * c["geom_points"] == 61
        assert c["ambient_dim"] == 2 * c["plane_dim"] == 122
        assert c["prev_push2_gain_per_point"] == p2c["gain_per_point_weierstrass"] == p2c["gain_per_point_dvr"] == 56
        assert c["gain_per_point_weierstrass"] == c["gain_per_point_dvr"] == 61
        assert c["dual_rank_match"] is True and c["nakayama_layer_passed"] is True
        assert c["n_hensel"] > 2 * c["max_H"] + 1
        assert c["new_units_over_push2"] == (c["gain_per_point_weierstrass"] - c["prev_push2_gain_per_point"]) * c["geom_points"] == 5
        assert c["open_units_after"] == (c["delta_per_point"] - c["gain_per_point_weierstrass"]) * c["geom_points"] == 0
        expected_bo_keys = set(c["push2_generators"]) | set(c["push3_new_generators"])
        assert set(c["branch_orders"].keys()) == expected_bo_keys
        for nm, ords in c["branch_orders"].items():
            assert len(ords) == c["n_branches"]
            for ov in ords:
                assert int(ov[2:] if ov.startswith(">=") else ov) >= 0
        oth_new += c["new_units_over_push2"]
        total_branches += c["n_branches"]
        rb = by_rule_calc.setdefault("PQ22R1_close", {"stratum": "other_122", "centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0})
        rb["centres"] += 1
        rb["open_before"] += p2c["open_units_after"]
        rb["new_over_push2"] += c["new_units_over_push2"]
        rb["open_after"] += c["open_units_after"]
    assert seen_oth == set(p2_open_oth.keys()) and oth_new == 10

    # 5. Exact 1-to-1 reconciliation against Push-2's 6 open PQ=0 centres
    assert s2_cert["f22_negative_selftest_passed"] is True
    p2_open_pq = {}
    for pl in p2_pq["places"]:
        for r in pl["centres"]:
            if r["open_after"] > 0:
                p2_open_pq[(pl["place"], r["idx"])] = r
    assert len(p2_open_pq) == 6
    seen_pq = set()
    pq_new = 0
    s1_pq_new = 0
    s2_pq_new = 0
    s2_ferrari_branches = 0

    for r in s1_cert["PQ11_centres"]:
        key = (r["place"], r["idx"])
        assert key in p2_open_pq and key not in seen_pq
        seen_pq.add(key)
        p2r = p2_open_pq[key]
        assert p2r["rule"] == "PQ-11" and r["rule"] == "PQ-11_close"
        assert r["push3_new_generators"] == EXPECTED_NEW_GENS["PQ-11_close"]
        assert r["geo"] == p2r["geo"] == 2 and r["mu"] == p2r["mu"] == 28
        assert r["delta_pt"] == p2r["delta_pt"] == 180 and r["delta_tot"] == r["delta_pt"] * r["geo"] == 360
        assert r["plane_dim"] == r["delta_tot"] == 360
        assert r["ambient_dim"] == 2 * r["plane_dim"] == 720
        assert r["pq2_pt"] == p2r["pq2_pt"] == 177 and r["pq2_tot"] == 354
        assert r["pq3_pt"] == 180 and r["pq3_tot"] == r["delta_tot"] == 360
        assert r["dim_pq3_primary"] == r["dim_pq3_independent"] == r["ambient_dim"] == 720
        assert r["dual_rank_match"] is True and r["nakayama_layer_passed"] is True
        assert r["n_used"] > 2 * r["max_H"] + 1
        assert r["new_units_over_push2"] == r["pq3_tot"] - r["pq2_tot"] == p2r["open_after"] == 6
        assert r["open_units_after"] == r["delta_tot"] - r["pq3_tot"] == 0
        expected_bo_keys = set(r["push2_generators"]) | set(r["push3_new_generators"])
        assert set(r["branch_orders"].keys()) == expected_bo_keys
        for nm, ords in r["branch_orders"].items():
            assert len(ords) == r["n_branches"]
            for ov in ords:
                assert int(ov[2:] if ov.startswith(">=") else ov) >= 0
        s1_pq_new += r["new_units_over_push2"]
        pq_new += r["new_units_over_push2"]
        total_branches += r["n_branches"]
        rb = by_rule_calc.setdefault("PQ-11_close", {"stratum": "PQ=0", "centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0})
        rb["centres"] += 1
        rb["open_before"] += p2r["open_after"]
        rb["new_over_push2"] += r["new_units_over_push2"]
        rb["open_after"] += r["open_units_after"]

    for r in s2_cert["centres"]:
        key = (r["place"], r["idx"])
        assert key in p2_open_pq and key not in seen_pq
        seen_pq.add(key)
        p2r = p2_open_pq[key]
        assert r["rule"] == p2r["rule"] in ("PQ-inf", "PQ-b0")
        assert r["push3_new_generators"] == EXPECTED_NEW_GENS[r["rule"]]
        assert r["geo"] == p2r["geo"] == 2 and r["mu"] == p2r["mu"]
        assert r["delta_pt"] == p2r["delta_pt"] and r["delta_tot"] == r["delta_pt"] * r["geo"] == p2r["delta_tot"]
        assert r["dim_A"] == r["delta_tot"]
        assert r["total_dim"] == 2 * r["delta_tot"]
        assert r["dim_A_plus"] == r["dim_A"] + r["mu"] * r["geo"]
        assert r["base_pt"] == p2r["base_pt"] and r["pq1_pt"] == p2r["pq1_pt"] and r["pq2_pt"] == p2r["pq2_pt"]
        assert r["pq3_pt"] == r["delta_pt"] and r["pq3_tot"] == r["delta_tot"]
        assert r["new_over_push2"] == r["pq3_tot"] - r["pq2_tot"] == p2r["open_after"]
        assert r["open_after"] == r["delta_tot"] - r["pq3_tot"] == 0
        assert r["nakayama_layer_passed"] is True
        assert r["ferrari_cubic_verified_all_branches"] is True
        assert r["n_used"] > 2 * r["max_H"] + 1
        assert set(r["push3_branch_orders"].keys()) == set(r["push3_new_generators"])
        for nm, ords in r["push3_branch_orders"].items():
            assert len(ords) == r["n_branches"]
            for ov in ords:
                assert int(ov[2:] if ov.startswith(">=") else ov) >= 0
        # Exact non-empty precision surplus key set (closes Codex Push-3 M4)
        assert set(r["push3_min_prec_surplus"].keys()) == set(r["push3_new_generators"])
        for nm, surp in r["push3_min_prec_surplus"].items():
            assert isinstance(surp, int) and surp > 0
        s2_pq_new += r["new_over_push2"]
        pq_new += r["new_over_push2"]
        s2_ferrari_branches += r["n_branches"]
        total_branches += r["n_branches"]
        rk = f"{r['rule']}_close"
        rb = by_rule_calc.setdefault(rk, {"stratum": "PQ=0", "centres": 0, "open_before": 0, "new_over_push2": 0, "open_after": 0})
        rb["centres"] += 1
        rb["open_before"] += p2r["open_after"]
        rb["new_over_push2"] += r["new_over_push2"]
        rb["open_after"] += r["open_after"]

    assert seen_pq == set(p2_open_pq.keys()) and pq_new == 36
    assert s1_pq_new == 12 and s2_pq_new == 24
    assert oth_new + s1_pq_new == 22 == s1_cert["summary"]["stream1_total_new_over_push2"] == m["new_disjoint_over_push2"]["stream1_total"]
    assert s2_pq_new == 24 == s2_cert["stream2_new_over_push2"] == m["new_disjoint_over_push2"]["stream2_total"]
    assert by_rule_calc == m["new_disjoint_over_push2"]["by_rule"]

    # 6. Global exact genus enclosure & serialized conclusion check
    total_delta = t5["baseline_P4_06"]["total_delta"]
    assert total_delta == 302909 == m["after_push3"]["total_delta"]
    total_new = oth_new + pq_new
    assert total_new == 46 == m["new_disjoint_over_push2"]["total_new_over_push2"]
    assert oth_new == m["new_disjoint_over_push2"]["other122_push3_total"]
    assert pq_new == m["new_disjoint_over_push2"]["PQ0_push3_total"]
    proved = p2["after_push2"]["proved_total"] + total_new
    assert proved == 302909 == m["after_push3"]["proved_total"]
    open_rem = total_delta - proved
    assert open_rem == 0 == m["after_push3"]["open_total"]
    assert m["after_push3"]["open_breakdown"] == {"PQ0_remaining": 0, "other122_remaining": 0}
    assert m["after_push3"]["proved_fraction"] == 1.0
    g_lo = p2["after_push2"]["genus_lower"]
    g_up = g_lo + open_rem
    assert g_lo == g_up == 6631 == m["after_push3"]["genus_lower"] == m["after_push3"]["genus_upper"] == m["after_push3"]["genus_exact"]
    assert m["after_push3"]["genus_bounds"] == EXPECTED_GENUS_BOUNDS

    vc = m["verification_coverage"]
    assert vc["f22_negative_selftest_passed"] is True
    assert vc["centres_closed_in_push3"] == 8
    assert vc["pq22r1_dual_weierstrass_dvr_matched"] == 2
    assert vc["pq11_dual_closure_matched"] == 2
    assert vc["stream2_ferrari_cubic_branches_verified"] == s2_ferrari_branches == 62
    assert vc["total_push3_branches_certified"] == total_branches == 107
    assert vc["all_nakayama_layers_passed"] is True
    assert vc["pq22_tight_tight_closed_points_certified"] == 2
    assert vc["stream2_Qi_places_certified"] == 4
    return total_new, oth_new, pq_new, proved, open_rem, g_lo, total_branches


def run_tamper_controls(m, t5, p1, p2, p2_pq, p2_oth, s1_sym, s1_cert, s2_sym, s2_cert):
    """Verify 8 in-memory tamper mutations (incl. all 4 Codex Push-3 M4 controls) immediately raise AssertionError."""
    def must_reject(label, mm=m, s1y=s1_sym, s1c=s1_cert, s2c=s2_cert):
        try:
            verify_master_dict(mm, t5, p1, p2, p2_pq, p2_oth, s1y, s1c, s2_sym, s2c)
            raise RuntimeError(f"Tamper control ({label}) was not caught!")
        except AssertionError:
            pass

    # 1. Tamper genus_exact
    m1 = copy.deepcopy(m); m1["after_push3"]["genus_exact"] = 6630
    must_reject("1: genus_exact", mm=m1)
    # 2. Tamper PQ-inf gain in by_rule
    m2 = copy.deepcopy(m); m2["new_disjoint_over_push2"]["by_rule"]["PQ-inf_close"]["new_over_push2"] = 0
    must_reject("2: by_rule", mm=m2)
    # 3. Duplicate PQ22R1 centre
    c3 = copy.deepcopy(s1_cert); c3["PQ22R1_centres"][1] = copy.deepcopy(c3["PQ22R1_centres"][0])
    must_reject("3: duplicate PQ22R1", s1c=c3)
    # 4. Negative branch order pole injection
    c4 = copy.deepcopy(s2_cert); c4["centres"][0]["push3_branch_orders"]["pi/w"][0] = "-1"
    must_reject("4: pole injection", s2c=c4)
    # 5. False serialized genus_bounds string (Codex M4)
    m5 = copy.deepcopy(m); m5["after_push3"]["genus_bounds"] = "g(C) = 9999"
    must_reject("5: false genus_bounds", mm=m5)
    # 6. Empty Stream 2 precision-surplus map (Codex M4)
    c6 = copy.deepcopy(s2_cert); c6["centres"][0]["push3_min_prec_surplus"] = {}
    must_reject("6: empty prec_surplus", s2c=c6)
    # 7. Inconsistent plane/ambient dimensions (Codex M4)
    c7 = copy.deepcopy(s1_cert); c7["PQ22R1_centres"][0]["ambient_dim"] = 999
    must_reject("7: inconsistent ambient_dim", s1c=c7)
    # 8. Symbolic diff_Qi changed to "0" with Boolean flags retained (Codex M4)
    y8 = copy.deepcopy(s1_sym); y8["PQ22_tight_tight_closed_points"][0]["diff_Qi"] = "0"
    must_reject("8: zero diff_Qi with True flag", s1y=y8)


def main():
    # 1. Active 8/8 F22 negative self-test (incl. Codex B1 uncentred nonroot)
    assert run_f22_negative_selftest() is True

    m = json.load(open(CERTS / "P4_PUSH3_MASTER_CERT.json", encoding="utf-8"))
    t5 = json.load(open(T5_MASTER, encoding="utf-8"))
    p1 = json.load(open(P1_MASTER, encoding="utf-8"))
    p2 = json.load(open(P2_MASTER, encoding="utf-8"))
    p2_pq = json.load(open(P2_PQ_PATH, encoding="utf-8"))
    p2_oth = json.load(open(P2_OTH_PATH, encoding="utf-8"))
    s1_sym = json.load(open(CERTS / "push3_stream1_sym.json", encoding="utf-8"))
    s1_cert = json.load(open(CERTS / "push3_stream1_cert.json", encoding="utf-8"))
    s2_sym = json.load(open(CERTS / "push3_stream2_sym.json", encoding="utf-8"))
    s2_cert = json.load(open(CERTS / "push3_stream2_cert.json", encoding="utf-8"))

    # 2. Strict upstream & local SHA-256 inventory pinning (incl. both consumed Push-2 ledgers!)
    assert sha256_file(T5_MASTER) == m["upstream_baselines"]["T5"]["t5_master_sha256"]
    assert sha256_file(P1_MASTER) == m["upstream_baselines"]["Push1"]["push1_master_sha256"]
    assert sha256_file(P2_MASTER) == m["upstream_baselines"]["Push2"]["push2_master_sha256"]
    assert sha256_file(P2_PQ_PATH) == p2["sha256"]["subcertificates"]["certs/push2_pq_dvr_cert.json"]
    assert sha256_file(P2_OTH_PATH) == p2["sha256"]["subcertificates"]["certs/push2_other122_cert.json"]
    assert set(m["sha256"]["scripts"].keys()) == EXPECTED_SCRIPTS
    assert set(m["sha256"]["subcertificates"].keys()) == EXPECTED_SUBCERTS
    for rel, exp in m["sha256"]["scripts"].items():
        got = sha256_file(HERE / rel)
        assert got == exp, f"Script SHA mismatch for {rel}: {got} != {exp}"
    for rel, exp in m["sha256"]["subcertificates"].items():
        got = sha256_file(HERE / rel)
        assert got == exp, f"Subcert SHA mismatch for {rel}: {got} != {exp}"

    # 3. Full semantic & arithmetic verification
    total_new, oth_new, pq_new, proved, open_rem, g_ex, total_branches = verify_master_dict(
        m, t5, p1, p2, p2_pq, p2_oth, s1_sym, s1_cert, s2_sym, s2_cert
    )

    # 4. Active tamper-mutation controls (8/8)
    run_tamper_controls(m, t5, p1, p2, p2_pq, p2_oth, s1_sym, s1_cert, s2_sym, s2_cert)

    print(
        f"PASS (strict read-only verification + 8/8 F22 selftests + 8/8 tamper controls): "
        f"7/7 scripts + 4/4 subcerts + 3/3 upstream masters + 2/2 Push-2 ledgers SHA-256 matched, "
        f"8/8 remaining open Push-2 centres closed ({total_branches} branches, 8/8 Nakayama), "
        f"+{total_new} disjoint units over Push-2 (+{oth_new} other_122, +{pq_new} PQ=0) -> "
        f"{proved:,} / 302,909 (100.000%), EXACT GENUS g(C) = {g_ex:,} (open={open_rem})!"
    )


if __name__ == "__main__":
    main()
