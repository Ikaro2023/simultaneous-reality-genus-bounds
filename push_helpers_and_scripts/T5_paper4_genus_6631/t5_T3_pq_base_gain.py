"""T5 Target 3: certified base-algebra gain over P(R)Q(R) = 0 using Lemma PQ-base
(t, tau_sigma integral at finite b; t/b, tau_sigma/b at b = inf; see t5_T3_pq_lemma.py).

For every centre over the two degree-2 places P(R) = 0, Q(R) = 0 this computes the certified
lower bound dim(A_c[gens]/A_c) (Prop. 2.1 + Weierstrass-order span; T5-hardened engine copy),
writing one resumable record per centre keyed by its identity.  Usage:
    python -B t5_T3_pq_base_gain.py [max_delta]
"""
import sys, json, os, hashlib, time
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
from p4_places import *
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_inspect import branch_orders, orders_nonneg

BASE = str(Path(__file__).resolve().parent)
PART = os.path.join(BASE, "logs", "pq_base_gain.partial.json")
OUT = os.path.join(BASE, "certs", "T3_pq_base_gain.json")
PLACES = {"P=0": [25, 6, 1], "Q=0": [25, P - 6, 1]}


def cid(name, c, d0c):
    return f"{name}|{c['kind']}|{c['psi']}|mu{c['mu']}|d{d0c}"


def run_centre(F, data, c, d0c, prec):
    cp = max(6 * d0c + 4 * c["mu"] + 60, 200)
    kp = 2 * d0c + 2
    for attempt in range(4):
        try:
            C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
            te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
            # Sanity check (necessary condition only; integrality is Lemma PQ-base): branch orders.
            # branch_orders certifies order >= min(s_prec, vp q) - ps q, and q <= mu, so any
            # s_prec >= mu * ps already certifies nonnegativity; +40 margin.  (Runtime fix: the
            # former 4 kp + 40 made the Puiseux Taylor shifts dominate at delta >= 180.)
            bprec = c["mu"] * max(te[0], se[0], 1) + 40
            bo = [branch_orders(C, g, E_sh, c["mu"], bprec) for g in (te, se)]
            assert all(orders_nonneg(x) for x in bo), f"base generator with a pole on a special branch {bo}"
            g = span_gain_lazy(C, [te, se], d0c, kp)
            return {"gain_per_point": g, "cp": cp, "kp": kp, "branch_check_s_prec": bprec, "pole_t": te[0], "pole_tau": se[0],
                    "branch_orders_t": [str(x) for x in bo[0]], "branch_orders_tau": [str(x) for x in bo[1]]}
        except PrecisionExhausted as ex:
            cp = 2 * cp                      # rebuild everything from the exact rows at higher precision
    raise RuntimeError("precision exhausted 4 times at " + str(c["psi"]))


def main():
    maxd = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
    done = json.load(open(PART)) if os.path.exists(PART) else {}
    todo = []
    for name, h in PLACES.items():
        F, data, cs = enumerate_centres(h, WID)
        for c in cs:
            F2 = c["F2"]
            tr = lambda r: F2.RX(c["emb_p"](r).coeffs()[:WID])
            rows = taylor_y([tr(r) for r in data[0]], c["beta"]) if c["kind"] == "fin" else [tr(r) for r in data[0][::-1]]
            d0c, br, D = centre_delta(F2, rows, c["mu"], WID)
            todo.append((d0c, name, h, c, F, data, br))
    todo.sort(key=lambda x: x[0])
    for d0c, name, h, c, F, data, br in todo:
        key = cid(name, c, d0c)
        if key in done or d0c > maxd:
            continue
        t0 = time.time()
        rec = run_centre(F, data, c, d0c, WID)
        rec.update({"place": name, "h": h, "kind": c["kind"], "mu": c["mu"], "d_res": c["d_res"],
                    "geom_points": F.deg * c["d_res"], "delta_per_point": d0c, "branches": [list(x) for x in br]})
        done[key] = rec
        json.dump(done, open(PART, "w"), indent=1, sort_keys=True)
        print(key, "gain", rec["gain_per_point"], "/", d0c, "x", rec["geom_points"], f"{time.time()-t0:.0f}s", flush=True)
    tot_d = sum(r["delta_per_point"] * r["geom_points"] for r in done.values())
    tot_g = sum(r["gain_per_point"] * r["geom_points"] for r in done.values())
    print("centres", len(done), "delta", tot_d, "certified base gain", tot_g)
    if maxd >= 10**9 and tot_d == 4856:
        cert = {"task": "T5/Target3 base gain", "lemma": "PQ-base (t5_T3_pq_lemma.py)", "centres": done,
                "delta_total": tot_d, "units_proved": tot_g,
                "script_sha256": hashlib.sha256(open(__file__, "rb").read()).hexdigest()}
        json.dump(cert, open(OUT, "w"), indent=1, sort_keys=True)


if __name__ == "__main__":
    main()
