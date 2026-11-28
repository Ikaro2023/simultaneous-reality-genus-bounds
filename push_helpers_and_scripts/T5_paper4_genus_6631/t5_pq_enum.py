import sys, json, time; sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
from p4_places import *
out=[]
for h in ([25,6,1],[25,P-6,1]):
    t0=time.time()
    prec = WID
    F, data, cs = enumerate_centres(h, prec)
    for c in cs:
        F2 = c["F2"]
        tr = lambda r: F2.RX(c["emb_p"](r).coeffs()[:prec])
        rows = taylor_y([tr(r) for r in data[0]], c["beta"]) if c["kind"] == "fin" else [tr(r) for r in data[0][::-1]]
        d0c, br, D = centre_delta(F2, rows, c["mu"], prec)
        rec={"h":h,"kind":c["kind"],"d_res":c["d_res"],"mu":c["mu"],"delta":d0c,"geo":F.deg*c["d_res"],"branches":[list(x) for x in br],"psi":c["psi"] if isinstance(c["psi"],str) else str(c["psi"])}
        out.append(rec); print(rec["kind"],rec["d_res"],rec["mu"],rec["delta"],rec["geo"],rec["branches"][:6],flush=True)
    print("time",time.time()-t0)
print("total delta", sum(r["delta"]*r["geo"] for r in out))
json.dump(out,open("logs/pq_centres.json","w"),indent=1)
