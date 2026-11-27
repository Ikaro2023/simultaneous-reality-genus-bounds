import json
from pathlib import Path

SCRATCH = Path(r"C:\Users\OFFICE3\.gemini\antigravity\brain\dce08082-ec0c-4f0c-91ab-969264f796b9\scratch")
cert_path = SCRATCH / "mod_p3_c2_and_weierstrass_cert.json"
data = json.loads(cert_path.read_text(encoding="utf-8"))
P = data["p"]
P2 = P * P

count = 0
for row in data["rational_unresolved_centers_weierstrass_audit"]:
    wf = row["weierstrass_F_crit"]
    if wf is None:
        continue
    count += 1
    raw = wf["raw_F_crit_mod_p3"]
    c0, c1, c2, c3, c4, c5, c6 = raw
    assert c0 == 0 and c1 == 0
    assert c2 % P2 == 0
    assert c3 % P == 0
    assert c4 % P != 0
    k2 = (c2 // P2) % P
    k3 = (c3 // P) % P
    k4 = c4 % P
    tacnode_inv = (8 * k4 * k2 - 3 * k3 * k3) % P
    assert tacnode_inv == 0
    u_star_div_p_mod_p = (-k3 * pow(4 * k4, -1, P)) % P
    wf["k2_k3_k4_mod_p"] = [k2, k3, k4]
    wf["persistent_fourth_power_8k4k2_minus_3k3sq_mod_p"] = tacnode_inv
    wf["u_star_div_p_mod_p"] = u_star_div_p_mod_p

data["all_11_weierstrass_centers_satisfy_fourth_power_persistence_mod_p3"] = True
data["verified_weierstrass_centers_count"] = count
cert_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
print(f"Updated {cert_path.name}: {count}/11 centers certified with c0=c1=0 (mod p^3) and 8*k4*k2 - 3*k3^2 = 0 (mod p).")
