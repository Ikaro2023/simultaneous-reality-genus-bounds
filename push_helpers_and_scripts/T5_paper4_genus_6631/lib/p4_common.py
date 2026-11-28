"""Read-only loader for the frozen Paper-4 release data (never writes into the release)."""
import gzip, hashlib, json, os, sys
from pathlib import Path
import numpy as np
import flint
flint.ctx.threads = 1          # T5 RAM-safety rule
sys.dont_write_bytecode = True
P = 1000003
D_R = 1156
N_B = 269
REL = Path(os.environ["PAPER4_RELEASE_ROOT"]) if "PAPER4_RELEASE_ROOT" in os.environ else Path(__file__).resolve().parents[3]
CT = REL / "companion_tables"
DATA = (REL / "baseline_scripts" / "genus_6631" / "data") if (REL / "baseline_scripts" / "genus_6631" / "data").exists() else (REL / "genus_6631" / "data")
SOURCE_SHA = "57ca947c1bc34d1b9af49116587a519fd7df2b7038fa516afc5a17062a6c2779"

def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def load_rows():
    blob = (CT / "cm_curve_E_mod_1000003.json.gz").read_bytes()
    assert hashlib.sha256(blob).hexdigest() == SOURCE_SHA, "coefficient file hash mismatch"
    src = json.loads(gzip.decompress(blob))
    rows = src["b_coeffs_ascending_R"]
    assert src["prime"] == P and len(rows) == N_B + 1 and all(len(r) == D_R + 1 for r in rows)
    return rows

def input_digests():
    names = [CT / "cm_curve_E_mod_1000003.json.gz", CT / "places.json", CT / "special_places.json",
             DATA / "Nt_red.npy", DATA / "Dt_red.npy", DATA / "Ns_red.npy", DATA / "Ds_red.npy"]
    return {n.name: sha_file(n) for n in names}
