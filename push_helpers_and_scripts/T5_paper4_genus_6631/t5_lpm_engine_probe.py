import sys; sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / "lib"))
from p4_places import *
from p4_inspect import branch_orders, branch_values
P_=P
for h in ([P_-25, 8, 1], [P_-25, P_-8, 1]):
    prec = min(WID, 2 + 260)
    F, data, cs = enumerate_centres(h, prec)
    for c in cs:
        print(h, c["kind"], c["mu"], c["d_res"])
        if c["kind"] != "binf": continue
        tr = lambda r: c["F2"].RX(c["emb_p"](r).coeffs()[:prec])
        rows = [tr(r) for r in data[0][::-1]]
        d0c, br, D = centre_delta(c["F2"], rows, c["mu"], prec)
        cp = min(prec, 6*d0c + 4*c["mu"] + 60)
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        kp = 2*d0c + 6
        te, se, den = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
        print(" delta", d0c, "branches", br, "pole t/b", te[0], "pole tau/b", se[0])
        print(" orders t/b", branch_orders(C, te, E_sh, c["mu"], 40), "tau/b", branch_orders(C, se, E_sh, c["mu"], 40))
        g = C.mul(te, C.u_pow(2)); g2 = C.mul(se, C.u_pow(2))
        print(" orders u^2 t/b", branch_orders(C, g, E_sh, c["mu"], 40), "u^2 tau/b", branch_orders(C, g2, E_sh, c["mu"], 40))
        bv = branch_values(E_sh, c["F2"], c["mu"], [C.RX([C.K(0)]*0)] and None or None, [], 8) if False else None
        print(" gain base", span_gain(C, [te, se], d0c, kp), " gain +u^2t/b", span_gain(C, [g], d0c, kp), " +both", span_gain(C,[g,g2],d0c,kp))
