"""T5 Target 2: apply Lemmas C3 (R^3 reg^2) and C4 (R^4 reg^1) at every matching open centre of
the 'other 122' places.  A rule is applied only if the reduced configuration is the lemma's on
EVERY special branch through the centre (t, resp. t/b, is already integral there, so every
centred valuation has one of these residues).  Generators are checked to have no pole on any
special branch (necessary-condition sanity check), and the certified rank is computed with the
T5-hardened engine.  Resumable; output certs/T2_rules.json.
usage: python -B t5_T2_apply.py [C3|C4|all] [max_field_degree]
"""
import sys, json, os, time, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
from p4_places import *
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_gens import f_elements
from p4_inspect import branch_orders, orders_nonneg, reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import r_cluster_gens

BASE = str(Path(__file__).resolve().parent)
PART = os.path.join(BASE, "logs", "T2_rules.partial.json")
OUT = os.path.join(BASE, "certs", "T2_rules.json")
RULES = {"C3": ([("R", 3, 1), ("reg", 2, 1)], ["GA", "w", "wth", "Y", "Z"]),
         "C4": ([("R", 4, 1), ("reg", 1, 1)], ["GA", "w", "wth"])}


def key_of(pl, r):
    return f"{pl['h']}|{r['kind']}|{r['centre']}|mu{r['mu']}|d{r['delta_per_point']}"


def run(c, F, data, r, rule):
    d0c = r["delta_per_point"]
    kp = 2 * d0c + 2
    cp = 10 * d0c + 4 * c["mu"] + 200
    binf = c["kind"] == "binf"
    for attempt in range(3):
        try:
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
            te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
            tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], 4 * kp)
            confs = []
            for br, FL, val, o in tv:
                assert val is not None and o >= 0
                KL = FL.K
                r0 = br["emb"](c["r0"])
                q = reduced_quintic(KL, r0, None if binf else br["emb"](c["beta"]), val, binf=binf)
                confs.append(config(KL, q, r0))
            want = sorted(RULES[rule][0])
            if not all(cf == want for cf in confs):
                return {"applied": False, "configs": [str(x) for x in confs]}
            base = span_gain_lazy(C, [te, se], d0c, kp)
            assert base == r["base_gain_per_point"], (base, r["base_gain_per_point"])
            f = f_elements(C, c["r0"], c["beta"], te, binf)
            gens, g = r_cluster_gens(C, f, se, c["r0"], kp, RULES[rule][1])
            bo = {}
            for nm, x in gens.items():
                o_ = branch_orders(C, x, E_sh, c["mu"], 4 * kp + 40)
                assert orders_nonneg(o_), f"{nm} has a pole on a special branch: {o_}"
                bo[nm] = [str(v) for v in o_]
            gain = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
            return {"applied": True, "rule": rule, "generators": list(gens), "branch_orders": bo,
                    "base_gain_per_point": base, "gain_per_point": gain, "cp": cp, "kp": kp}
        except PrecisionExhausted:
            cp *= 2
    raise RuntimeError("precision")


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    maxdeg = int(sys.argv[2]) if len(sys.argv) > 2 else 99
    rules = list(RULES) if which == "all" else [which]
    cert = json.load(open(os.path.join(BASE, "lib", "p4_06_certificate.json")))
    open_cfg = {}
    for oc in cert["open_centres_other122"]:
        open_cfg.setdefault(tuple(oc["h"]), []).append(oc)
    bs = json.load(open(os.path.join(BASE, "lib", "base_sweep.json")))
    done = json.load(open(PART)) if os.path.exists(PART) else {}
    for pl in bs:
        if pl["h"] is None or tuple(pl["h"]) not in open_cfg:
            continue
        ocs = open_cfg[tuple(pl["h"])]
        target = [rl for rl in rules if any(oc["configs"] == [" ".join(f"{a}^{m}" for a, m, d in sorted(RULES[rl][0]))] for oc in ocs)]
        if not target or len(pl["h"]) - 1 > maxdeg:
            continue
        F, data, cs = None, None, None
        for idx, r in enumerate(pl["centres"]):
            if r["base_gain_per_point"] >= r["delta_per_point"]:
                continue
            k = key_of(pl, r)
            if k in done:
                continue
            if F is None:
                F, data, cs = enumerate_centres(pl["h"], WID)
            c = cs[idx]
            assert (c["kind"], c["mu"]) == (r["kind"], r["mu"])
            for rl in target:
                t0 = time.time()
                rec = run(c, F, data, r, rl)
                if rec["applied"]:
                    break
            rec.update({"h": pl["h"], "kind": r["kind"], "mu": r["mu"], "delta_per_point": r["delta_per_point"],
                        "geom_points": r["geom_points"]})
            done[k] = rec
            json.dump(done, open(PART, "w"), indent=1, sort_keys=True)
            print(k, rec.get("rule"), rec.get("base_gain_per_point"), "->", rec.get("gain_per_point"), "/", r["delta_per_point"],
                  "x", r["geom_points"], f"{time.time()-t0:.0f}s", flush=True)
    tot = sum((v["gain_per_point"] - v["base_gain_per_point"]) * v["geom_points"] for v in done.values() if v.get("applied"))
    print("new units", tot)
    json.dump({"centres": done, "new_units": tot,
               "script_sha256": hashlib.sha256(open(__file__, "rb").read()).hexdigest()}, open(OUT, "w"), indent=1, sort_keys=True)


if __name__ == "__main__":
    main()
