#!/usr/bin/env python3
"""Exact SymPy/Groebner + Hensel + Weierstrass certification of Lemma PQ13R1
(PQ^1 PQ^3 R^1: 2 centres of deg 2, 4 geom pts, 76 open units).

LEMMA PQ13R1.
Let v be a rank-one valuation centered at a closed point above P(R)Q(R) != 0 where every special
branch has reduced configuration PQ^1 PQ^3 R^1 (simple root z_rho at rho and triple pole cluster
{x, y, z} at rhobar for the conjugate roots {rho, rhobar} of X in {P, Q} with vanishing residue V).
Then v(x) = v(y) = v(z) =: E, all pairwise differences x-y, y-z, z-x have exact valuation E,
and v(e1(x,y,z)) = E, v(e2(x,y,z)) = 2*E, so:
  v(V) = 3*E,  v(F_fer') = 2*E,  v(Pr) = 2*E,  v(tau_bary) >= E   (all exact!).
Hence V^2/Fd^3, Fd^3/V^2, Fd/Pr, Pr/Fd, V^2/Pr^3, Pr^3/V^2, tb^3/V, tb^2/Fd, tb^2/Pr, V/Fd,
V/Pr, V*tb/Fd^2, and V*tb/Pr^2 are ALL arithmetically integral at every rank-one valuation!

Proof summary (all polynomial/Groebner facts certified below):
  Let x be the root paired with z_rho (so h(x) = h(z_rho) = +1/(12*V)*(1+o(1)) by (L3), gamma=0),
  and {y, z} paired with each other (h(y) = h(z)).
  Near rhobar, w*Phi'(w) = V + O(w) = (w-x)(w-y)(w-z)*B(w), so V = -B(0)*x*y*z and
  v(V) = v(x) + v(y) + v(z). By Paper 4 Eq. (eq:triple) at gamma = 0:
    96*y*(y-x)^3*(y-z)^3*B(y)^3*h(y) = B(y)^2*Q0(x,y,z) + Theta,
    Q0(x,y,z) = -8*(9*x^2*y*z + x^2*z^2 - 29*x*y^2*z + 9*x*y*z^2 + 10*y^4).
  1. v(x) > max(v(y), v(z)): Q0(0,y,z) = -80*y^4 gives h(y) = -5/(6*B*(y-z)^3)*(1+o(1)) and
     h(z) = +5/(6*B*(y-z)^3)*(1+o(1)) (opposite signs whether v(y)=v(z) or v(y)!=v(z)) -> excluded.
  2. v(x) < min(v(y), v(z)): Q0(y,x,z) = -80*x^4*(1+o(1)) gives v(h(x)) = -3*v(x) > -v(V) -> excluded.
  3. v(y) < v(x) < v(z) (symm. v(z) < v(x) < v(y)): v(h(y)) = -3*v(y) > -v(z)-v(x)-v(y) = v(h(z)) -> excluded.
  4. v(x) = v(y) = E < v(z) (symm. v(x)=v(z)<v(y)):
     - non-tight (v(x-y)=E): Q0(x,y,0) = -80*y^4 gives v(h(y)) = -3*E > -2*E-v(z) = v(h(z)) -> excluded.
     - tight (v(x-y)=C>E): h(z) = +1/(12*V)*(1+o(1)) = h(x)*(1+o(1)) while h(y) = -h(x)*(1+o(1))
       (opposite sign to h(z), p != 2) -> excluded.
  5. v(z) = E1 < v(x) = v(y) = E2 (symm. v(y)<v(x)=v(z)):
     - tight (v(x-y)=C>E2): v(h(x)) = -E1 + E2 - 3*C < -E1 - 2*E2 = -v(V) -> excluded.
     - non-tight: v(h(z)) = -3*E1 > -E1 - 2*E2; for v(h(y)) to rise above -E1-2*E2 requires
       [z^2]Q0(x,y,z) = -8*x*(9*y + x) = 0 => x == -9*y, at which h(x) = (-1/1350)/(B*y^2*z) !=
       (+1/108)/(B*y^2*z) = h(z_rho) (1350 + 108 = 1458 != 0 mod p) -> excluded.
  6. Therefore v(x) = v(y) = v(z) = E.
     Matching h(x) = -1/(12*B*x*y*z) gives Hx(x,y,z) := y*z*Q0(y,x,z) + 8*(x-y)^3*(x-z)^3 = 0.
     - Tight {x,y} (p2=1): Hx(1,1,p3) = -80*p3*(p3-1)^2 != 0 -> excluded.
     - Tight {y,z} (p2=p3=s): Q0(1,s,s) = -80*s^2*(s-1)^2 != 0 -> h(y) = -h(z), opposite signs -> excluded.
     - Triple collapse around c0 != 0 (v(d_i) >= C > E): v(h(z_rho)) = -3*E > E - 4*C requires
       q3(x) = 0 while h(y) = h(z) -> excluded by Lemma C2 resultant (317520, 119246400 != 0 mod p).
     - Equal depth with distinct nonzero residues (1, p2, p3): GF(p) Groebner bases prove
       e1 = 1+p2+p3 != 0 and e2 = p2+p3+p2*p3 != 0.                                             QED.
"""
import hashlib
import json
import sys
import time
from pathlib import Path
import sympy as sp

sys.dont_write_bytecode = True
T5_LIB = Path(__file__).resolve().parent.parent / "T5_paper4_genus_6631" / "lib"
sys.path.insert(0, str(T5_LIB))
import flint
flint.ctx.threads = 1

from p4_common import P
from p4_places import WID, enumerate_centres, build_centre, base_elements
from p4_alg import span_gain_lazy, PrecisionExhausted
from p4_gens import f_elements
from p4_inspect import branch_orders, orders_nonneg, reduced_quintic, branch_values
from p4_stage2 import config
from t5_gens import pair_invariants
from p4_apply_new_clusters import certify_branches_hensel

HERE = Path(__file__).resolve().parent
OUT = HERE / "certs" / "other122_pq13r1_cert.json"


def cert_symbolic():
    w, x, y, z, p2, p3, T = sp.symbols("w x y z p2 p3 T")
    f = (w - x) * (w - y) * (w - z)
    P2 = sp.diff(f, w, 1)
    P3 = w * sp.diff(f, w, 2) - 2 * sp.diff(f, w, 1)
    P4 = w**2 * sp.diff(f, w, 3) - 3 * w * sp.diff(f, w, 2) + 6 * sp.diff(f, w, 1)
    Q0 = sp.expand((12 * P4 * P2 - 20 * P3**2).subs(w, y))
    Q0x = sp.expand(Q0.subs({x: y, y: x}, simultaneous=True))
    assert sp.expand(Q0.subs(x, 0) + 80 * y**4) == 0
    assert sp.expand(Q0.subs(z, 0) + 80 * y**4) == 0
    assert sp.Poly(Q0, x, y, z).coeff_monomial((2, 0, 2)) == -8
    # Case 5: x = -9*y check:
    qB_y = sp.Poly(Q0, z).nth(2)  # -8*x*(9*y + x)
    assert sp.expand(qB_y + 8 * x * (9 * y + x)) == 0
    hx_at_m9 = sp.simplify(sp.Poly(Q0x, z).nth(2).subs(x, -9 * y) / (96 * (-9 * y) * (-10 * y)**3 * (-1)))
    hz_rho = sp.simplify(-1 / (12 * (-9 * y) * y))
    diff_case5 = sp.simplify(hx_at_m9 - hz_rho)
    assert diff_case5 == sp.Rational(-1, 1350) / y**2 - sp.Rational(1, 108) / y**2
    num5, den5 = sp.fraction(sp.simplify(diff_case5 * y**2))
    assert int(num5) % P != 0 and int(den5) % P != 0

    # Equal depth: Hx = y*z*Q0x + 8*(x-y)^3*(x-z)^3
    Hx = sp.expand(y * z * Q0x + 8 * (x - y)**3 * (x - z)**3)
    hx_eq = sp.expand(Hx.subs({x: 1, y: p2, z: p3}))
    qy = sp.expand(Q0.subs({x: 1, y: p2, z: p3}))
    qz = sp.expand(Q0.subs({x: 1, y: p3, z: p2}))
    hy_eq_hz = sp.expand(p3 * (p3 - 1)**3 * qy + p2 * (p2 - 1)**3 * qz)
    dist = sp.expand(p2 * p3 * (p2 - 1) * (p3 - 1) * (p2 - p3))
    assert sp.expand(hx_eq.subs(p2, 1) + 80 * p3 * (p3 - 1)**2) == 0
    assert sp.expand(Q0.subs({x: 1, y: p2, z: p2}) + 80 * p2**2 * (p2 - 1)**2) == 0
    gb = {}
    for nm, ex in (("e1=1+p2+p3", 1 + p2 + p3), ("e2=p2+p3+p2*p3", p2 + p3 + p2 * p3)):
        G = sp.groebner([hx_eq, hy_eq_hz, sp.expand(T * dist - 1), ex], p2, p3, T, modulus=P, order="grevlex")
        assert list(G.exprs) == [1]
        gb[nm] = "1 in ideal over GF(p)"
    return {
        "Q0_at_x0": "-80*y^4",
        "Q0_at_z0": "-80*y^4",
        "case5_hx_minus_hzrho_coeff": str(sp.simplify(diff_case5 * y**2)),
        "tight_xy_Hx": "-80*p3*(p3 - 1)^2",
        "tight_yz_Q0": "-80*s^2*(s - 1)^2",
        "equal_depth_groebner": gb,
    }


def main():
    t0 = time.time()
    sym = cert_symbolic()
    print("Symbolic cert for Lemma PQ13R1 PASS:", json.dumps(sym), flush=True)

    p4_cert = json.load(open(T5_LIB / "p4_06_certificate.json"))
    bs = json.load(open(T5_LIB / "base_sweep.json"))
    by_h = {tuple(pl["h"]): pl for pl in bs if pl["h"] is not None}

    ocs = [x for x in p4_cert["open_centres_other122"] if x["configs"] == ["PQ^1 PQ^3 R^1"]]
    print(f"Targeted PQ13R1 centres: {len(ocs)}, open = {sum((x['delta_per_point']-x['proved_per_point'])*x['geom_points'] for x in ocs)}", flush=True)

    results = []
    tot_open_before = tot_new = 0
    for oc in ocs:
        pl = by_h[tuple(oc["h"])]
        F, data, cs = enumerate_centres(pl["h"], WID)
        matched = None
        for idx, r in enumerate(pl["centres"]):
            c = cs[idx]
            if (c["kind"], c["mu"], r["delta_per_point"], r["base_gain_per_point"]) != (oc["kind"], oc["mu"], oc["delta_per_point"], oc["proved_per_point"]):
                continue
            d0c = r["delta_per_point"]
            kp_chk = 2 * d0c + 2
            cp_chk = 4 * d0c + 4 * c["mu"] + 120
            C_chk, E_chk, Eb_chk, Nt_chk, _, d0_chk = build_centre(F, data, c, cp_chk)
            tv_chk = branch_values(E_chk, c["F2"], c["mu"], Nt_chk, [Eb_chk, [d0_chk]], 4 * kp_chk)
            binf = c["kind"] == "binf"
            strs = sorted({" ".join(f"{a}^{m}" if d == 1 else f"{a}^{m}(d{d})" for a, m, d in config(FL.K, reduced_quintic(FL.K, br["emb"](c["r0"]), None if binf else br["emb"](c["beta"]), val, binf=binf), br["emb"](c["r0"]))) for br, FL, val, _ in tv_chk})
            if strs == ["PQ^1 PQ^3 R^1"]:
                matched = (idx, r, c)
                break
        assert matched is not None
        idx, r, c = matched
        d0c = r["delta_per_point"]
        kp = 2 * d0c + 2
        cp = 10 * d0c + 4 * c["mu"] + 200
        binf = c["kind"] == "binf"
        C, E_sh, Eb_sh, Nt_sh, Ns_sh, d0 = build_centre(F, data, c, cp)
        n_br, n_hensel, max_H = certify_branches_hensel(E_sh, c["F2"], c["mu"], 4 * kp + 40)
        te, se, _ = base_elements(C, Eb_sh, Nt_sh, Ns_sh, d0, kp)
        b_el = C.add(C.const(c["beta"]), C.y_el()) if not binf else C.const(C.K(1))
        s_el = C.sub(b_el, te)
        ot = branch_orders(C, te, E_sh, c["mu"], n_hensel)
        os_ = branch_orders(C, s_el, E_sh, c["mu"], n_hensel)
        is_P = all(isinstance(v, int) and v > 0 for v in os_)
        is_Q = all(isinstance(v, int) and v > 0 for v in ot)
        assert is_P ^ is_Q, (ot, os_)
        V_el = s_el if is_P else te

        f = f_elements(C, c["r0"], c["beta"], te, binf)
        pi = pair_invariants(C, f, se, kp)
        Fd, Pr, tb = pi["Fd"], pi["Pr"], pi["tb"]
        m = C.mul
        pb = kp + 10
        V2 = m(V_el, V_el)
        Fd2 = m(Fd, Fd)
        Fd3 = m(Fd2, Fd)
        Pr2 = m(Pr, Pr)
        Pr3 = m(Pr2, Pr)
        tb2 = m(tb, tb)
        tb3 = m(tb2, tb)
        gens = {
            "V^2/Fd^3": C.div(V2, Fd3, pb),
            "Fd^3/V^2": C.div(Fd3, V2, pb),
            "Fd/Pr": C.div(Fd, Pr, pb),
            "Pr/Fd": C.div(Pr, Fd, pb),
            "V^2/Pr^3": C.div(V2, Pr3, pb),
            "Pr^3/V^2": C.div(Pr3, V2, pb),
            "tb^3/V": C.div(tb3, V_el, pb),
            "tb^2/Fd": C.div(tb2, Fd, pb),
            "tb^2/Pr": C.div(tb2, Pr, pb),
            "V/Fd": C.div(V_el, Fd, pb),
            "V/Pr": C.div(V_el, Pr, pb),
            "V*tb/Fd^2": C.div(m(V_el, tb), Fd2, pb),
            "V*tb/Pr^2": C.div(m(V_el, tb), Pr2, pb),
        }
        bo = {}
        for nm, el in gens.items():
            ords = branch_orders(C, el, E_sh, c["mu"], n_hensel)
            assert len(ords) == n_br and orders_nonneg(ords), (pl["h"], nm, ords)
            bo[nm] = [str(v) for v in ords]

        base = span_gain_lazy(C, [te, se], d0c, kp)
        assert base == r["base_gain_per_point"]
        gain = span_gain_lazy(C, [te, se] + list(gens.values()), d0c, kp)
        nu = (gain - base) * r["geom_points"]
        ob = (d0c - base) * r["geom_points"]
        tot_open_before += ob
        tot_new += nu
        print(
            f"  [PQ13R1] PQ^1 PQ^3 R^1 h={pl['h']} is_P={is_P} | "
            f"{base} -> {gain}/{d0c} (+{nu}, open={(d0c-gain)*r['geom_points']})",
            flush=True,
        )
        results.append({
            "rule": "PQ13R1", "config": "PQ^1 PQ^3 R^1", "h": pl["h"], "kind": r["kind"],
            "centre": r["centre"], "mu": r["mu"],
            "key": f"{pl['h']}|{r['kind']}|{r['centre']}|mu{r['mu']}|d{d0c}",
            "vanishing_factor": "P" if is_P else "Q",
            "n_branches": n_br, "n_hensel": n_hensel, "max_H": max_H,
            "base_gain_per_point": base, "gain_per_point": gain,
            "delta_per_point": d0c, "geom_points": r["geom_points"],
            "new_units": nu, "open_units": (d0c - gain) * r["geom_points"],
            "generators": list(gens.keys()), "branch_orders": bo,
        })

    cert = {
        "lemma": "Lemma PQ13R1 (gamma=0 triple pole {x,y,z} paired with simple conjugate PQ^1 root z_rho)",
        "prime": P,
        "symbolic": sym,
        "centres_total": len(results),
        "open_before": tot_open_before,
        "proved_new": tot_new,
        "open_after": tot_open_before - tot_new,
        "elapsed_sec": round(time.time() - t0, 2),
        "centres": results,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE ({cert['elapsed_sec']}s): PQ13R1 proved_new={tot_new}/{tot_open_before}. Wrote {OUT}", flush=True)


if __name__ == "__main__":
    main()
