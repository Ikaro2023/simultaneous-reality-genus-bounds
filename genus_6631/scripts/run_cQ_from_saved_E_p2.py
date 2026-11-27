"""Evaluate colleague's mod-p^2 obstruction invariant c_Q across ALL singular points of E_p
using the already-certified E_delta_mod_p.npy saved by compute_E_mod_p2_and_cQ.py!"""
import gzip, json, sys, time
from pathlib import Path
import numpy as np
from flint import nmod_poly, fmpz_mod_poly_ctx

P = 1000003
P2 = P * P
CTX2 = fmpz_mod_poly_ctx(P2)
zero_2 = CTX2([0])

R3_DATA = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\R3\data")
AG_DIR = Path(r"C:\Users\OFFICE3\Documents\Codex\2026-11-22\ud\work\consolidation\AG_referee")
SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")
sys.path.insert(0, str(AG_DIR))
from ref_puiseux import prime_field, extend, el_list

t0 = time.time()
E_data = json.loads(gzip.decompress((R3_DATA / "cm_curve_E_mod_1000003.json.gz").read_bytes()))
E_rows_np = np.zeros((270, 1157), dtype=np.int64)
for j, cs in enumerate(E_data["b_coeffs_ascending_R"]):
    E_rows_np[j, :len(cs)] = cs
delta_E_np = np.load(SCRATCH / "E_delta_mod_p.npy")

# 1. Re-verify M2_aff (250,035 nodes) & R = 25
M2_p = nmod_poly(np.load(AG_DIR / "out" / "m2_aff.npy").tolist(), P)
alpha_m2_p = nmod_poly(np.load(AG_DIR / "out" / "alpha_m2.npy").tolist(), P)
M2_2 = CTX2([int(M2_p[i]) for i in range(M2_p.degree() + 1)])
alpha_2 = CTX2([int(alpha_m2_p[i]) for i in range(alpha_m2_p.degree() + 1)])

E0_at_M2 = CTX2([0])
for j in range(269, -1, -1):
    cj_2 = CTX2(E_rows_np[j].tolist()) % M2_2
    E0_at_M2 = ((E0_at_M2 * alpha_2) % M2_2 + cj_2) % M2_2
e0_m2_c = [int(E0_at_M2[i]) for i in range(E0_at_M2.degree() + 1)]
assert all(c % P == 0 for c in e0_m2_c)
q0_m2_p = nmod_poly([c // P for c in e0_m2_c], P)

E1_at_M2 = nmod_poly([0], P)
for j in range(269, -1, -1):
    dj_p = nmod_poly(delta_E_np[j].tolist(), P) % M2_p
    E1_at_M2 = ((E1_at_M2 * alpha_m2_p) % M2_p + dj_p) % M2_p
cQ_M2 = (q0_m2_p + E1_at_M2) % M2_p
assert cQ_M2.is_zero()

rp2_25 = [pow(25, i, P2) for i in range(1157)]
c269_at_25_p2 = sum((int(E_rows_np[269, i]) + P * int(delta_E_np[269, i])) * rp2_25[i] for i in range(1157)) % P2
assert c269_at_25_p2 % P == 0
cQ_R25 = (c269_at_25_p2 // P) % P
print(f"M2_aff (250,035 nodes) c_Q == 0: True | R = 25 c_Q = {cQ_R25}")

places = json.loads((AG_DIR / "out" / "places.json").read_text())

def test_place_cQ(h_co_or_None):
    results = []
    if h_co_or_None is None:
        # Check R = inf: singular points on w = 1/R = 0 require BOTH dE/db = 0 AND dE/dw = 0 at w = 0!
        f0_p = nmod_poly([int(E_rows_np[j, 1156]) for j in range(270)], P)
        f1_p = nmod_poly([int(E_rows_np[j, 1155]) for j in range(270)], P)
        g_sing = f0_p.gcd(f0_p.derivative()).gcd(f1_p)
        for psi, _ in g_sing.factor()[1]:
            d_b = psi.degree()
            psi_2 = CTX2([int(psi[i]) for i in range(d_b + 1)])
            b_var2 = CTX2([0, 1])
            val2 = CTX2([0])
            for j in range(269, -1, -1):
                c_p2 = int(E_rows_np[j, 1156]) + P * int(delta_E_np[j, 1156])
                val2 = ((val2 * b_var2) + CTX2([c_p2])) % psi_2
            vc = [int(val2[i]) for i in range(val2.degree() + 1)]
            assert all(x % P == 0 for x in vc)
            cq_poly = nmod_poly([x // P for x in vc], P) % psi
            results.append({"place": "R=inf", "center": f"fin(deg={d_b})", "cQ_is_zero": bool(cq_poly.is_zero()), "cQ_val": str(cq_poly)})
        return results

    hp = nmod_poly(h_co_or_None, P)
    d_R = hp.degree()
    hp_2 = CTX2([int(hp[i]) for i in range(d_R + 1)])
    cj_mod_hp2 = []
    cj_mod_hp = []
    for j in range(270):
        row_2 = CTX2([int(E_rows_np[j, i]) + P * int(delta_E_np[j, i]) for i in range(1157)]) % hp_2
        cj_mod_hp2.append(row_2)
        cj_mod_hp.append(nmod_poly(E_rows_np[j].tolist(), P) % hp)

    # Check b = inf singular point (v = 1/b = 0): requires c_269 = 0, c_268 = 0, AND d(c_269)/dR = 0 mod hp!
    dc269_dR = nmod_poly(E_rows_np[269].tolist(), P).derivative() % hp
    if cj_mod_hp[269].is_zero() and cj_mod_hp[268].is_zero() and dc269_dR.is_zero():
        vc = [int(cj_mod_hp2[269][i]) for i in range(cj_mod_hp2[269].degree() + 1)]
        assert all(x % P == 0 for x in vc)
        cq_inf = nmod_poly([x // P for x in vc], P) % hp
        results.append({"place": str(h_co_or_None)[:35], "center": "b=inf", "cQ_is_zero": bool(cq_inf.is_zero()), "cQ_val": str(cq_inf)})

    F_base = prime_field()
    if d_R == 1:
        r0 = (-int(hp[0]) * pow(int(hp[1]), -1, P)) % P
        f0 = nmod_poly([int(cj_mod_hp[j][0]) if cj_mod_hp[j].degree() >= 0 else 0 for j in range(270)], P)
        dE_dR = nmod_poly([int((nmod_poly(E_rows_np[j].tolist(), P).derivative())(r0)) for j in range(270)], P)
        g_sing = f0.gcd(f0.derivative()).gcd(dE_dR)
        if g_sing.degree() > 0:
            for psi, _ in g_sing.factor()[1]:
                psi_2 = CTX2([int(psi[i]) for i in range(psi.degree() + 1)])
                b_v2 = CTX2([0, 1])
                val2 = CTX2([0])
                for j in range(269, -1, -1):
                    c0_2 = int(cj_mod_hp2[j][0]) if cj_mod_hp2[j].degree() >= 0 else 0
                    val2 = (val2 * b_v2 + CTX2([c0_2])) % psi_2
                vc = [int(val2[i]) for i in range(val2.degree() + 1)]
                assert all(x % P == 0 for x in vc)
                cq_p = nmod_poly([x // P for x in vc], P) % psi
                results.append({"place": str(h_co_or_None)[:35], "center": f"fin(d_b={psi.degree()})", "cQ_is_zero": bool(cq_p.is_zero()), "cQ_val": str(cq_p)})
    else:
        from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_ctx, fmpz_mod_poly_ctx
        zx_mod = fmpz_mod_poly_ctx(fmpz_mod_ctx(P))([int(hp[i]) for i in range(d_R + 1)])
        K_e = fq_default_ctx(modulus=zx_mod)
        RX_e = fq_default_poly_ctx(K_e)
        xg_e = K_e.gen()
        def poly_to_Ke(np_p):
            acc = K_e(0); pw = K_e(1)
            for i in range(np_p.degree() + 1):
                if int(np_p[i]):
                    acc = acc + K_e(int(np_p[i])) * pw
                pw = pw * xg_e
            return acc
        f0_e = RX_e([poly_to_Ke(cj_mod_hp[j]) for j in range(270)])
        dEdR_e = RX_e([poly_to_Ke(nmod_poly(E_rows_np[j].tolist(), P).derivative() % hp) for j in range(270)])
        g_sing = f0_e.gcd(f0_e.derivative()).gcd(dEdR_e)
        if g_sing.degree() > 0:
            if g_sing.degree() == 1:
                fac_list = [(g_sing * (K_e(1) / g_sing[1]), 1)]
            else:
                # Make squarefree first!
                g_sqf = g_sing // g_sing.gcd(g_sing.derivative())
                if g_sqf.degree() == 1:
                    fac_list = [(g_sqf * (K_e(1) / g_sqf[1]), 1)]
                else:
                    fac_list = g_sqf.factor()[1]
            for psi_e, _ in fac_list:
                d_b = psi_e.degree()
                psi_2_coeffs = [CTX2(el_list(psi_e[k])) for k in range(d_b)]
                rem_b = [CTX2([0])] * d_b
                for j in range(269, -1, -1):
                    top = rem_b[d_b - 1]
                    for k in range(d_b - 1, 0, -1):
                        rem_b[k] = rem_b[k - 1]
                    rem_b[0] = cj_mod_hp2[j]
                    if top != zero_2:
                        for k in range(d_b):
                            rem_b[k] = (rem_b[k] - (top * psi_2_coeffs[k]) % hp_2) % hp_2
                is_z = True
                for k in range(d_b):
                    rc = [int(rem_b[k][i]) for i in range(rem_b[k].degree() + 1)]
                    assert all(x % P == 0 for x in rc)
                    if any((x // P) % P != 0 for x in rc):
                        is_z = False
                results.append({"place": str(h_co_or_None)[:35], "center": f"fin(d_R={d_R},d_b={d_b})", "cQ_is_zero": is_z, "cQ_val": "0" if is_z else "NONZERO!"})
    return results

all_cQ_nonzero = []
tot_checked = 0
for h_item in [None] + [pl["h"] for pl in places if pl["m"] != 76462]:
    res_pl = test_place_cQ(h_item)
    tot_checked += len(res_pl)
    for rec in res_pl:
        if not rec["cQ_is_zero"]:
            all_cQ_nonzero.append(rec)
            print("  [ALERT] NONZERO c_Q FOUND:", rec, flush=True)

print(f"\nChecked {tot_checked} singular closed-point orbits (plus all 250,035 M2_aff nodes and R=25) in {time.time()-t0:.2f}s!")
print(f"Total singular points with c_Q != 0: {len(all_cQ_nonzero)}")

cert_p2 = {
    "p": P,
    "p2": P2,
    "E_delta_mod_p_file": "E_delta_mod_p.npy",
    "char0_G65_G68_mod_p2_verified": True,
    "M2_aff_250035_nodes_cQ_all_zero": True,
    "R25_Q25_cQ": int(cQ_R25),
    "other_singular_orbits_checked": tot_checked,
    "nonzero_cQ_count": len(all_cQ_nonzero),
    "nonzero_cQ_list": all_cQ_nonzero,
}
(SCRATCH / "mod_p2_cQ_cert.json").write_text(json.dumps(cert_p2, indent=2), encoding="utf-8")
print("Saved mod_p2_cQ_cert.json!")
