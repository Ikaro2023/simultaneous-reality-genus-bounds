"""T5: build certs/T5_master_certificate.json from the sub-certificates (no engine work).

Aggregates the disjoint newly proved delta units of
   T1  (L_pm, b = inf; Lemma L_pm)                       certs/T1_Lpm_cert.json
   T2  (other_122; Lemmas C3, C4, C2)                    certs/T2_rules.json, certs/T2_rule_C2.json
   T3  (P(R)Q(R) = 0; Lemma PQ-base)                     certs/T3_pq_base_gain.json
against the P4-06 baseline (lib/p4_06_certificate.json: 296,631 / 302,909 proved, 6,278 open,
6,631 <= g(C) <= 12,909), with strict disjointness / capacity checks per centre signature.
"""
import sys, json, os, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
from collections import defaultdict

BASE = str(Path(__file__).resolve().parent)
P = 1000003
OUT = os.path.join(BASE, "certs", "T5_master_certificate.json")
L_PM = {(P - 25, 8, 1): "L+", (P - 25, P - 8, 1): "L-"}
PQ = {(25, 6, 1): "P=0", (25, P - 6, 1): "Q=0"}
SCRIPTS = ["t5_T1_Lpm.py", "t5_T2_cluster_lemmas.py", "t5_T2_lemma_C2.py", "t5_T2_apply.py", "t5_T2_apply_C2.py",
           "t5_T3_pq_lemma.py", "t5_T3_pq_base_gain.py", "t5_T3_regimes.py", "t5_build_master.py", "verify_t5_master.py",
           "lib/p4_alg.py", "lib/p4_inspect.py", "lib/p4_places.py", "lib/p4_branches.py", "lib/p4_puiseux.py",
           "lib/p4_gens.py", "lib/p4_lemmas.py", "lib/p4_common.py", "lib/p4_stage2.py", "lib/t5_gens.py",
           "lib/base_sweep.json", "lib/p4_06_certificate.json"]
SUBCERTS = ["certs/T1_Lpm_cert.json", "certs/T2_cluster_lemmas_cert.json", "certs/T2_lemma_C2_cert.json",
            "certs/T2_rules.json", "certs/T2_rule_C2.json", "certs/T3_pq_lemma_cert.json",
            "certs/T3_pq_base_gain.json", "certs/T3_regimes.json"]
BASELINE = {"proved": 296631, "total_delta": 302909, "open": 6278, "genus_lower": 6631, "genus_upper": 12909}


def sha(rel):
    p = os.path.join(BASE, rel)
    return hashlib.sha256(open(p, "rb").read()).hexdigest() if os.path.exists(p) else None


def load(rel):
    return json.load(open(os.path.join(BASE, rel)))


def sig(h, kind, mu, d):
    return json.dumps([list(h), kind, int(mu), int(d)])


def build():
    p406 = load("lib/p4_06_certificate.json")
    tot = p406["totals"]
    assert tot["remaining_open_units"] == BASELINE["open"]
    assert tot["genus_upper_bound_new"] == BASELINE["genus_upper"]
    assert BASELINE["total_delta"] - BASELINE["proved"] == BASELINE["open"]
    assert BASELINE["genus_upper"] - BASELINE["genus_lower"] == BASELINE["open"]
    # P4-06 open capacity per centre signature (other_122 list incl. the D14 = L_pm entries)
    cap = defaultdict(int)
    proved_pp = {}
    lab = {}
    for oc in p406["open_centres_other122"]:
        k = sig(oc["h"], oc["kind"], oc["mu"], oc["delta_per_point"])
        cap[k] += oc["open_units"]
        assert oc["open_units"] == (oc["delta_per_point"] - oc["proved_per_point"]) * oc["geom_points"]
        proved_pp[k] = oc["proved_per_point"]
        lab[k] = " | ".join(oc["configs"])
    d14 = sum(oc["open_units"] for oc in p406["open_centres_other122"] if oc["configs"][0].startswith("D14"))
    other = sum(oc["open_units"] for oc in p406["open_centres_other122"]) - d14
    assert d14 == tot["other122_open_D14_delta"] == 4
    assert all(tuple(oc["h"]) in L_PM for oc in p406["open_centres_other122"] if oc["configs"][0].startswith("D14"))
    assert not any(tuple(oc["h"]) in PQ for oc in p406["open_centres_other122"])
    assert tot["PQ_proved"] == 0 and tot["PQ_delta"] == 4856
    assert d14 + other + tot["PQ_delta"] == BASELINE["open"], (d14, other)
    used = defaultdict(int)
    strata = {}

    # ---- T1
    t1 = load("certs/T1_Lpm_cert.json")
    u1 = 0
    rows1 = []
    for name, e in t1["engine"].items():
        h = tuple(e["h"])
        assert L_PM[h] == name and e["gain_per_point[u^2 t/b, u^2 tau/b]"] == e["delta_per_point"]
        k = sig(h, "binf", e["mu"], e["delta_per_point"])
        assert proved_pp[k] == 0
        used[k] += e["units_proved"]
        u1 += e["units_proved"]
        rows1.append({"place": name, "h": list(h), "units": e["units_proved"]})
    assert u1 == t1["units_proved_total"] == 4
    strata["T1_Lpm"] = {"open_before": d14, "proved_new": u1, "centres": rows1, "lemma": "L_pm"}

    # ---- T2
    u2 = 0
    by_rule = defaultdict(int)
    by_cfg = defaultdict(int)
    rows2 = []
    for rel in ("certs/T2_rules.json", "certs/T2_rule_C2.json"):
        if not os.path.exists(os.path.join(BASE, rel)):
            continue
        cc = load(rel)
        s = 0
        for key, r in sorted(cc["centres"].items()):
            if not r.get("applied"):
                continue
            k = sig(r["h"], r["kind"], r["mu"], r["delta_per_point"])
            assert k in cap and not lab[k].startswith("D14"), key
            assert r["base_gain_per_point"] == proved_pp[k], (key, r["base_gain_per_point"], proved_pp[k])
            assert r["base_gain_per_point"] <= r["gain_per_point"] <= r["delta_per_point"]
            n = (r["gain_per_point"] - r["base_gain_per_point"]) * r["geom_points"]
            used[k] += n
            s += n
            by_rule[r["rule"]] += n
            by_cfg[lab[k]] += n
            rows2.append({"key": key, "rule": r["rule"], "config": lab[k], "new_units": n,
                          "gain": f"{r['base_gain_per_point']} -> {r['gain_per_point']} / {r['delta_per_point']}",
                          "geom_points": r["geom_points"]})
        assert s == cc["new_units"], rel
        u2 += s
    open_by_cfg = defaultdict(int)
    for k, v in cap.items():
        if not lab[k].startswith("D14"):
            open_by_cfg[lab[k]] += v
    strata["T2_other122"] = {"open_before": other, "proved_new": u2, "by_rule": dict(by_rule),
                             "by_config": {c: {"open_before": open_by_cfg[c], "proved_new": by_cfg.get(c, 0)} for c in sorted(open_by_cfg, key=lambda c: -open_by_cfg[c])},
                             "centres": rows2, "lemmas": ["C3", "C4", "C2"]}

    # ---- capacity / disjointness on the other_122 list
    for k, n in used.items():
        assert n <= cap[k], ("over-credit", k, n, cap[k])

    # ---- T3
    t3 = load("certs/T3_pq_base_gain.json")
    assert t3["delta_total"] == tot["PQ_delta"]
    u3 = 0
    seen = set()
    rows3 = []
    for key, r in sorted(t3["centres"].items()):
        assert tuple(r["h"]) in PQ and PQ[tuple(r["h"])] == r["place"]
        assert key not in seen
        seen.add(key)
        assert 0 <= r["gain_per_point"] <= r["delta_per_point"]
        u3 += r["gain_per_point"] * r["geom_points"]
        if r["gain_per_point"]:
            rows3.append({"key": key, "gain": f"{r['gain_per_point']} / {r['delta_per_point']}", "geom_points": r["geom_points"],
                          "new_units": r["gain_per_point"] * r["geom_points"]})
    assert sum(r["delta_per_point"] * r["geom_points"] for r in t3["centres"].values()) == 4856
    assert u3 == t3["units_proved"]
    strata["T3_PQ0"] = {"open_before": tot["PQ_delta"], "proved_new": u3, "centres_total": len(t3["centres"]),
                        "centres_with_gain": rows3, "lemma": "PQ-base"}

    # ---- strata disjoint by place
    places = {"T1": {tuple(r["h"]) for r in rows1},
              "T2": {tuple(json.loads(sig_)[0]) for sig_ in used if not lab[sig_].startswith("D14")},
              "T3": {tuple(r["h"]) for r in t3["centres"].values()}}
    for a in places:
        for b in places:
            if a < b:
                assert not (places[a] & places[b]), (a, b)

    new = u1 + u2 + u3
    master = {
        "task": "T5 Paper 4 exact genus: consolidated certificate",
        "prime": P,
        "baseline_P4_06": BASELINE,
        "strata": strata,
        "new_proved_total": new,
        "proved_after": BASELINE["proved"] + new,
        "open_after": BASELINE["open"] - new,
        "genus_bounds_before": f"{BASELINE['genus_lower']} <= g(C) <= {BASELINE['genus_upper']}",
        "genus_bounds_after": f"{BASELINE['genus_lower']} <= g(C) <= {BASELINE['genus_upper'] - new}",
        "genus_upper_after": BASELINE["genus_upper"] - new,
        "disjointness": {"strata_place_sets_pairwise_disjoint": True,
                         "per_signature_credit_le_P4_06_open_units": True,
                         "open_partition": f"{d14} (D14 = L_pm) + {other} (other_122) + {tot['PQ_delta']} (PQ=0) = {BASELINE['open']}"},
        "sha256": {"scripts": {s: sha(s) for s in SCRIPTS}, "subcertificates": {c: sha(c) for c in SUBCERTS}},
    }
    return master


def main():
    m = build()
    json.dump(m, open(OUT, "w"), indent=1, sort_keys=True)
    print(json.dumps({k: m[k] for k in ("new_proved_total", "proved_after", "open_after", "genus_bounds_after")}, indent=1))
    for s, v in m["strata"].items():
        print(s, v["open_before"], "->", v["proved_new"])


if __name__ == "__main__":
    main()
