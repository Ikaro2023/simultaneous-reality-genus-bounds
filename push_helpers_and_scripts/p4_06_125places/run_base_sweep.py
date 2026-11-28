"""Sweep: plane delta and certified base-algebra gain at every centre of the 122 'other'
special places and of R = inf.  Writes base_sweep.json (deterministic, no timings)."""
import sys, json
sys.dont_write_bytecode = True
from p4_places import *

def centre_records(h, m):
    prec = min(WID, m + 260)
    F, data, cs = enumerate_centres(h, prec)
    recs = []
    for c in cs:
        F2 = c["F2"]
        tr = lambda r: F2.RX(c["emb_p"](r).coeffs()[:prec])
        rows = taylor_y([tr(r) for r in data[0]], c["beta"]) if c["kind"] == "fin" else [tr(r) for r in data[0][::-1]]
        d0c, br, D = centre_delta(F2, rows, c["mu"], prec)
        cp = min(prec, 6 * d0c + 4 * c["mu"] + 60)
        while True:
            try:
                C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
                te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, 2 * d0c + 2)
                g = span_gain(C, [te, se], d0c, 2 * d0c + 2)
                break
            except PrecisionExhausted:
                assert cp < prec, "precision ceiling reached"
                cp = min(prec, 2 * cp)
        geo = F.deg * c["d_res"]
        recs.append({"kind": c["kind"], "centre": c["psi"] if c["kind"] == "fin" and F.deg == 1 else c["kind"],
                     "d_res": c["d_res"], "mu": c["mu"], "branches": sorted([list(b) for b in br], reverse=True),
                     "delta_per_point": d0c, "geom_points": geo, "delta_total": geo * d0c,
                     "base_gain_per_point": g, "base_gain_total": geo * g,
                     "pole_t": te[0], "pole_tau": se[0]})
        print("   ", recs[-1]["kind"], c["d_res"], c["mu"], d0c, g, flush=True)
    return recs

def main():
    pl = json.load(open(CT / "places.json"))
    others = [x for x in pl if x["m"] not in (6, 76462, 2548)]
    assert len(others) == 122
    targets = [(x["h"], x["m"], x["deg"]) for x in others] + [(None, 138, 1)]
    import os, gc, time
    out = json.load(open("base_sweep.partial.json")) if os.path.exists("base_sweep.partial.json") else []
    for i, (h, m, deg) in enumerate(targets):
        if i < len(out):
            assert out[i]["h"] == h
            continue
        in_d14 = True if h is None else nmod_poly(h, P).gcd(D14).degree() > 0
        print(i, h if h is None else h[:3], m, deg, "D14" if in_d14 else "", flush=True)
        for attempt in range(200):
            try:
                recs = centre_records(h, m)
                break
            except MemoryError:
                gc.collect()
                print("   MemoryError (host RAM exhausted) - retrying in 20 s", flush=True)
                time.sleep(20)
        else:
            raise RuntimeError("persistent MemoryError")
        out.append({"h": h, "m_disc": m, "deg_P": deg, "in_D14": in_d14, "centres": recs,
                    "delta": sum(r["delta_total"] for r in recs), "base_gain": sum(r["base_gain_total"] for r in recs)})
        json.dump(out, open("base_sweep.partial.json", "w"))
    json.dump(out, open("base_sweep.json", "w"), indent=1, sort_keys=True)
    oth = [r for r in out if r["h"] is not None]
    print("other122 delta", sum(r["delta"] for r in oth), "base gain", sum(r["base_gain"] for r in oth))
    print("Rinf delta", out[-1]["delta"], "base gain", out[-1]["base_gain"])

if __name__ == "__main__":
    main()
