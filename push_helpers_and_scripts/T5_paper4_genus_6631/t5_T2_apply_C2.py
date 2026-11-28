"""T5 Target 2: apply Lemma C2 (R^2 reg^3, t5_T2_lemma_C2.py) at every matching open centre of
the 'other 122' places.  Uses the identical per-centre routine `run` of t5_T2_apply.py (config
check on EVERY special branch, base gain re-derived and compared with P4-06, generators checked
pole-free on every special branch, certified rank with the T5-hardened engine).
Generators: g0/g1@R (v = d), Y = Ffer'/(zeta g0) (v >= 2D/3), Z = Y^3 g1/g0 (v >= 2D/3), and
A1..A6 (see r_cluster_gens_C2), all integral by Lemma C2 and the ultrametric inequality.
Resumable; output certs/T2_rule_C2.json.   usage: python -B t5_T2_apply_C2.py
"""
import sys, json, os, time, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import t5_T2_apply as A           # sets up lib path, flint threads = 1
from p4_places import enumerate_centres, WID
from t5_gens import r_cluster_gens as _rcg, pair_invariants

BASE = A.BASE
PART = os.path.join(BASE, "logs", "T2_rule_C2.partial.json")
OUT = os.path.join(BASE, "certs", "T2_rule_C2.json")
A.RULES["C2"] = ([("R", 2, 1), ("reg", 3, 1)], ["w", "Y", "Z", "C2X"])
LABEL = "R^2 reg^3"


def r_cluster_gens_C2(C, f, tau, r0, kp, which):
    """t5_gens.r_cluster_gens plus the Lemma-C2 consequences (valuations with v(zeta) = 0, pairing
    {xi, eta_i}|{eta_j, eta_k}: v(Ffer') = v(Pr) = 2D exactly, v(tb) >= D, v(g0) = d = 4D/3, v(g1/g0) = -d):
       A1 = Ffer'^2 g1 / (zeta^2 g0^3)   v = 4D - 2d - d        = 0
       A2 = tb zeta g0 / Ffer'           v >= D + d - 2D        = D/3
       A3 = tb^2 / g0                    v >= 2D - d            = 2D/3
       A4 = tb^3 / g0^2                  v >= 3D - 2d           = D/3
       A5 = Pr / g0                      v = 2D - d             = 2D/3
       A6 = Pr / Ffer'                   v = 2D - 2D            = 0"""
    out, g = _rcg(C, f, tau, r0, kp, [x for x in which if x != "C2X"])
    if "C2X" in which:
        pb = kp + 8
        inv = pair_invariants(C, f, tau, kp)
        Fd, Pr, tb, zt = inv["Fd"], inv["Pr"], inv["tb"], f[4]
        m = C.mul
        out["A1=Ffer'^2 g1/(zeta^2 g0^3)"] = C.div(m(m(Fd, Fd), g[1]), m(m(zt, zt), m(m(g[0], g[0]), g[0])), pb)
        out["A2=tb zeta g0/Ffer'"] = C.div(m(m(tb, zt), g[0]), Fd, pb)
        out["A3=tb^2/g0"] = C.div(m(tb, tb), g[0], pb)
        out["A4=tb^3/g0^2"] = C.div(m(m(tb, tb), tb), m(g[0], g[0]), pb)
        out["A5=Pr/g0"] = C.div(Pr, g[0], pb)
        out["A6=Pr/Ffer'"] = C.div(Pr, Fd, pb)
    return out, g


A.r_cluster_gens = r_cluster_gens_C2      # used by A.run (C3/C4 behaviour unchanged: no "C2X" there)


def main():
    cert = json.load(open(os.path.join(BASE, "lib", "p4_06_certificate.json")))
    open_h = {tuple(oc["h"]) for oc in cert["open_centres_other122"] if oc["configs"] == [LABEL]}
    bs = json.load(open(os.path.join(BASE, "lib", "base_sweep.json")))
    done = json.load(open(PART)) if os.path.exists(PART) else {}
    for pl in bs:
        if pl["h"] is None or tuple(pl["h"]) not in open_h:
            continue
        F = None
        for idx, r in enumerate(pl["centres"]):
            if r["base_gain_per_point"] >= r["delta_per_point"]:
                continue
            k = A.key_of(pl, r)
            if k in done:
                continue
            if F is None:
                F, data, cs = enumerate_centres(pl["h"], WID)
            c = cs[idx]
            assert (c["kind"], c["mu"]) == (r["kind"], r["mu"])
            t0 = time.time()
            rec = A.run(c, F, data, r, "C2")
            rec.update({"h": pl["h"], "kind": r["kind"], "mu": r["mu"], "delta_per_point": r["delta_per_point"],
                        "geom_points": r["geom_points"]})
            done[k] = rec
            json.dump(done, open(PART, "w"), indent=1, sort_keys=True)
            print(k, rec.get("rule"), rec.get("base_gain_per_point"), "->", rec.get("gain_per_point"), "/",
                  r["delta_per_point"], "x", r["geom_points"], f"{time.time()-t0:.0f}s", flush=True)
    tot = sum((v["gain_per_point"] - v["base_gain_per_point"]) * v["geom_points"] for v in done.values() if v.get("applied"))
    print("new units", tot)
    json.dump({"centres": done, "new_units": tot, "lemma_cert": "certs/T2_lemma_C2_cert.json",
               "run_routine": "t5_T2_apply.run",
               "script_sha256": hashlib.sha256(open(__file__, "rb").read()).hexdigest(),
               "routine_sha256": hashlib.sha256(open(A.__file__, "rb").read()).hexdigest()},
              open(OUT, "w"), indent=1, sort_keys=True)


if __name__ == "__main__":
    main()
