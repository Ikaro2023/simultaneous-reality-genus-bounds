"""T5 Target 2 diagnostics: special-branch cluster depths at representative open centres (not credited)."""
import sys, json
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
import flint
flint.ctx.threads = 1
from flint import fq_default_poly_ctx
from p4_places import *
from p4_inspect import reduced_quintic, branch_values
from p4_stage2 import config
from t5_inspect import branch_quartics

REPS = {"R^4 reg": [858355, 1], "R^2 reg^3": [618079, 1], "R^3 reg^2": [22500, 1], "R reg^4": [614699, 1],
        "PQ1 PQ3 R": [35165, 130060, 1], "0^3 R reg": [403959, 1], "PQ1 PQ1 R^3": [525740, 1], "PQ1 PQ2 R^2": [313639, 44727, 1]}


def run(name, h, want_mu=None):
    pl = [x for x in json.load(open(str(Path(__file__).resolve().parent / "lib" / "base_sweep.json"))) if x["h"] and x["h"][:len(h)] == h]
    hh = pl[0]["h"]
    m = pl[0]["m_disc"]
    prec = min(WID, m + 260)
    F, data, cs = enumerate_centres(hh, prec)
    out = []
    for c, r in zip(cs, pl[0]["centres"]):
        if r["base_gain_per_point"] >= r["delta_per_point"]:
            continue
        cp = min(prec, 6 * r["delta_per_point"] + 4 * c["mu"] + 80)
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        binf = c["kind"] == "binf"
        tv = branch_values(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], 60)
        KL = tv[0][1].K
        br0, FL, val, o = tv[0]
        r0 = br0["emb"](c["r0"])
        q = reduced_quintic(KL, r0, None if binf else br0["emb"](c["beta"]), val, binf=binf)
        tags = config(KL, q, r0)
        cents = [("R", None)]
        RX = fq_default_poly_ctx(KL)
        Fq = RX(q)
        for fac, mm in Fq.factor()[1]:
            if fac.degree() == 1:
                x = -fac[0] / fac[1]
                if x != r0:
                    cents.append(("const", x))
        # centres given in the branch field of the first branch; for other branches re-embed is
        # identical when all branches share the base field (true for these representatives)
        bq = branch_quartics(E_sh, c["F2"], c["mu"], Nt_sh, [Eb_sh, [d0]], c["r0"], c["beta"], binf, 40,
                             [(a, b_) for a, b_ in cents])
        rec = {"name": name, "h": hh, "kind": c["kind"], "mu": c["mu"], "delta": r["delta_per_point"],
               "base": r["base_gain_per_point"], "config": tags and " ".join(f"{a}^{m_}" for a, m_, d in tags),
               "t_values": sorted(set(str(x[2]) for x in tv)), "branches": bq}
        out.append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k != "branches"}))
        for b_ in bq:
            print("   q", b_["q"], "t_ord", b_["t_order"], "f_ord", b_["f_orders"], "slopes", b_["slopes"])
    return out


if __name__ == "__main__":
    names = sys.argv[1:] or list(REPS)
    allr = []
    for n in names:
        allr += run(n, REPS[n])
    json.dump(allr, open(str(Path(__file__).resolve().parent / "logs" / "T2_inspect_") + "_".join(x.replace(" ", "").replace("^", "") for x in names) + ".json", "w"), indent=1)
