"""Regression check (writes only logs/engine_regression.json): re-runs representative centres of
every credited rule with the CURRENT lib/p4_alg.py and compares the certified gains with the
records in the certificates (computed before the native-truncation performance change).
"""
import sys, json, os, time, hashlib
from pathlib import Path
sys.dont_write_bytecode = True
BASE = str(Path(__file__).resolve().parent)
sys.path.insert(0, BASE)
import t5_T2_apply_C2 as AC2      # imports t5_T2_apply (as A) and registers rule C2
A = AC2.A
import t5_T3_pq_base_gain as T3
from p4_places import enumerate_centres, centre_delta, taylor_y, WID

out = {"p4_alg_sha256": hashlib.sha256(open(os.path.join(BASE, "lib", "p4_alg.py"), "rb").read()).hexdigest(), "cases": []}


def primitive_identities():
    """old Python primitives vs the native flint calls now used in lib/p4_alg.py (random tests)."""
    import random
    from flint import fq_default_ctx, fq_default_poly_ctx
    random.seed(20261128)
    K = fq_default_ctx(1000003, 2)
    RX = fq_default_poly_ctx(K)
    g = K.gen()
    rnd = lambda n: RX([K(random.randrange(1000003)) + K(random.randrange(1000003)) * g for _ in range(n)])
    def inv_old(s, m):
        sc = s.coeffs()
        i0 = K(1) / sc[0]
        o = [i0] + [K(0)] * (m - 1)
        for k in range(1, m):
            acc = K(0)
            for i in range(1, min(k + 1, len(sc))):
                acc = acc + sc[i] * o[k - i]
            o[k] = -i0 * acc
        return RX(o)
    ok = True
    for _ in range(300):
        a, b = rnd(random.randrange(0, 70)), rnd(random.randrange(0, 70))
        n = random.randrange(1, 90)
        mod = RX([K(0)] * n + [K(1)])
        ok &= (a.truncate(n) == (a % mod if a.degree() >= n else a)) and a.mul_low(b, n) == (a * b) % mod
        s = rnd(random.randrange(1, 70))
        if not s.coeffs()[0].is_zero():
            ok &= s.inverse_series_trunc(n) == inv_old(s, n)
    return ok


out["primitive_identities_ok"] = primitive_identities()
print("primitive identities", out["primitive_identities_ok"], flush=True)
bs = json.load(open(os.path.join(BASE, "lib", "base_sweep.json")))
t2 = json.load(open(os.path.join(BASE, "certs", "T2_rules.json")))["centres"]
t2c = json.load(open(os.path.join(BASE, "logs", "T2_rule_C2.partial.json")))
for h, rule, src in (([22500, 1], "C3", t2), ([858355, 1], "C4", t2), ([618079, 1], "C2", t2c)):
    pl = [x for x in bs if x["h"] == h][0]
    F, data, cs = enumerate_centres(h, WID)
    for idx, r in enumerate(pl["centres"]):
        if r["base_gain_per_point"] >= r["delta_per_point"]:
            continue
        k = A.key_of(pl, r)
        t0 = time.time()
        rec = A.run(cs[idx], F, data, r, rule)
        ok = rec["applied"] and rec["gain_per_point"] == src[k]["gain_per_point"] and rec["base_gain_per_point"] == src[k]["base_gain_per_point"]
        out["cases"].append({"key": k, "rule": rule, "gain_new": rec["gain_per_point"], "gain_cert": src[k]["gain_per_point"], "ok": ok})
        print(k, rule, rec["gain_per_point"], src[k]["gain_per_point"], ok, f"{time.time()-t0:.0f}s", flush=True)
done = json.load(open(T3.PART))
for name in ("P=0", "Q=0"):
    F, data, cs = enumerate_centres(T3.PLACES[name], WID)
    for c in cs:
        if c["mu"] not in (10, 9, 21) or c["kind"] != "fin":
            continue
        F2 = c["F2"]
        tr = lambda r_: F2.RX(c["emb_p"](r_).coeffs()[:WID])
        rows = taylor_y([tr(r_) for r_ in data[0]], c["beta"])
        d0c, br, D = centre_delta(F2, rows, c["mu"], WID)
        k = T3.cid(name, c, d0c)
        if k not in done:
            continue
        t0 = time.time()
        rec = T3.run_centre(F, data, c, d0c, WID)
        ok = rec["gain_per_point"] == done[k]["gain_per_point"]
        out["cases"].append({"key": k, "rule": "T3 base", "gain_new": rec["gain_per_point"], "gain_cert": done[k]["gain_per_point"], "ok": ok})
        print(k, rec["gain_per_point"], done[k]["gain_per_point"], ok, f"{time.time()-t0:.0f}s", flush=True)
        break
out["all_ok"] = out["primitive_identities_ok"] and all(x["ok"] for x in out["cases"])
json.dump(out, open(os.path.join(BASE, "logs", "engine_regression.json"), "w"), indent=1, sort_keys=True)
print("ALL OK" if out["all_ok"] else "MISMATCH")
