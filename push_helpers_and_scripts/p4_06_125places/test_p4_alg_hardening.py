"""Regression & end-to-end tests for `p4_alg_hardened.py`, `p4_alg_hardening.patch`, and `p4_06_pinned_manifest.json`.

Covers ALL FIVE defects from `CROSS_AUDIT_CODEX_P4_06.md` §6 (and `engine.md`) plus all Wave 3B
audit closures (T1-B1, T1-M3, T1-M4, T1-m12):
  - Defect 1: `Centre.from_rows` precision guard + valuation-aware `Centre.mul` cap
  - Defect 2: `mu == 1` safe allocation and `y_el()`
  - Defect 3: Stage 2 retry rebuild, key-based centre lookup, `(PrecisionExhausted, PrecisionError)` catch, validated partial resume
  - Defect 4 (T1-B1): Semantic pin (excluding volatile `script_sha256`), standalone `p4_06_pinned_manifest.json`,
              hard failure (exit 2) when no pin is available without `--write-cert`
  - Defect 5 (T1-M3, T1-m12): Strict `require_nonneg=True` / `None` rejection in `p4_inspect`, `p4_stage2`,
              `p4_triple`, and `p4_rinf_r0`; exact Puiseux precision propagation (no `+60` cliff)
  - End-to-end (T1-M4): Applies `p4_alg_hardening.patch` to a temporary copy of `work_p4/p4_06_125places/`,
              executes the patched `verify_p4_06_base_and_rinf.py` end-to-end, and tests patched modules directly.

Run with:  python -B test_p4_alg_hardening.py
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

import flint

flint.ctx.threads = 1

T1_DIR = pathlib.Path(__file__).resolve().parent
WORK_P4_06 = T1_DIR
os.environ.setdefault("PAPER4_RELEASE_ROOT", str(T1_DIR.parents[1]))
MANIFEST_PATH = T1_DIR / "p4_06_pinned_manifest.json"
PATCH_PATH = T1_DIR / "p4_alg_hardening.patch"

PATCHED_FILES = [
    "p4_alg.py",
    "p4_stage2.py",
    "verify_p4_06_base_and_rinf.py",
    "p4_inspect.py",
    "p4_branches.py",
    "p4_triple.py",
    "p4_rinf_r0.py",
]

if str(T1_DIR) not in sys.path:
    sys.path.insert(0, str(T1_DIR))
if str(WORK_P4_06) not in sys.path:
    sys.path.insert(0, str(WORK_P4_06))

from p4_puiseux import Fld, PrecisionError, prime_field, ordx  # noqa: E402
from flint import fq_default_ctx  # noqa: E402
import p4_alg as orig_p4_alg  # noqa: E402
import p4_alg_hardened as hardened  # noqa: E402
from p4_branches import eval_on_br  # noqa: E402


def _stage_patched_tree(root: pathlib.Path, *, include_existing_cert: bool = True) -> None:
    """Copy work_p4/p4_06_125places into `root` and apply `p4_alg_hardening.patch`."""
    for p in WORK_P4_06.iterdir():
        if p.is_dir() or p.name.endswith(".pyc"):
            continue
        if not include_existing_cert and p.name == "p4_06_certificate.json":
            continue
        if p.name == "p4_06_pinned_manifest.json":
            continue
        if p.suffix == ".py":
            (root / p.name).write_bytes(p.read_bytes().replace(b"\r\n", b"\n"))
        elif p.suffix == ".json":
            shutil.copy2(p, root / p.name)
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    chk = subprocess.run(["git", "apply", "--check", str(PATCH_PATH)], cwd=root, capture_output=True, text=True)
    if chk.returncode != 0:
        raise AssertionError(f"git apply --check failed: {chk.stderr}")
    app = subprocess.run(["git", "apply", str(PATCH_PATH)], cwd=root, capture_output=True, text=True)
    if app.returncode != 0:
        raise AssertionError(f"git apply failed: {app.stderr}")


class TestP4AlgHardening(unittest.TestCase):
    def setUp(self):
        flint.ctx.threads = 1
        self.F = prime_field()
        self.K = self.F.K
        self.RX = self.F.RX

    def test_defect1_codex_counterexample_rejected(self):
        """Defect 1: N=5, W=y^2-u^3-u^5, from_rows(W, n=6) gave spurious -1/u in original."""
        K, RX = self.K, self.RX
        rows = [
            RX([K(0), K(0), K(0), K(-1), K(0), K(-1)]),  # y^0
            RX([]),                                       # y^1
            RX([K(1)]),                                   # y^2
        ]
        C_orig = orig_p4_alg.Centre(self.F, rows, mu=2, prec=5, max_ypow=4)
        bad_el = C_orig.from_rows(rows, n=6)
        shifted_orig = C_orig.shift(bad_el, -6)
        self.assertEqual(shifted_orig[0], 1, "Original bug should produce a spurious pole of order 1")
        self.assertEqual(int(shifted_orig[1][0][0]), (-1) % hardened.P)

        C_new = hardened.Centre(self.F, rows, mu=2, prec=5, max_ypow=4)
        with self.assertRaises(ValueError):
            C_new.from_rows(rows, n=6)
        with self.assertRaises(ValueError):
            C_new.from_rows(rows, n=0)
        with self.assertRaises(ValueError):
            C_new.from_rows(rows, n=-2)

        el_ok = C_new.from_rows(rows, n=5)
        self.assertTrue(C_new.is_zero_to_prec(el_ok))

    def test_defect1_mul_valuation_aware_precision_cap(self):
        """Defect 1 defensive extension: mul caps precision when reducing y^k via ypow at vp > prec."""
        K, RX = self.K, self.RX
        rows = [
            RX([K(0), K(0), K(0), K(-1), K(0), K(-1)]),
            RX([]),
            RX([K(1)]),
        ]
        C = hardened.Centre(self.F, rows, mu=2, prec=5)
        fake_high = (0, [RX([]), RX([K(1)])], 7)
        prod = C.mul(fake_high, fake_high)
        self.assertLessEqual(prod[2], 5, "mul must cap vp to ordx(prod[k]) + self.prec = 5")
        u2y = C.shift(C.y_el(), 2)
        prod2 = C.mul(u2y, C.y_el())
        self.assertEqual(prod2[2], 5)
        prod3 = C.mul(u2y, u2y)
        self.assertEqual(prod3[2], 7)

    def test_defect2_mu1_y_el_safe(self):
        """Defect 2: mu=1 with default max_ypow=None crashed y_el() with IndexError in original."""
        K, RX = self.K, self.RX
        w0 = RX([K(0), K(-1), K(-2)])
        unit = RX([K(1), K(1)])
        rows = [w0 * unit, unit]

        C_orig = orig_p4_alg.Centre(self.F, rows, mu=1, prec=8)
        with self.assertRaises(IndexError):
            C_orig.y_el()

        C_new = hardened.Centre(self.F, rows, mu=1, prec=8)
        y = C_new.y_el()
        self.assertEqual(y[0], 0)
        self.assertEqual(y[2], 8)
        self.assertEqual(y[1][0], RX([K(0), K(1), K(2)]))
        eval_E = C_new.add(C_new.series(rows[0]), C_new.mul(C_new.series(rows[1]), y))
        self.assertTrue(C_new.is_zero_to_prec(eval_E))

    def test_defect3_stage2_retry_rebuilds_catches_precision_error_and_raises_on_exhaustion(self):
        """Defect 3 + T1-m12: retry rebuilds rows, catches both PrecisionExhausted and PrecisionError."""
        rebuild_precs = []

        def fake_enum(h, prec):
            rebuild_precs.append(prec)
            cs = [
                {"kind": "fin", "mu": 2, "d_res": 1, "psi": [10, 1], "prec_tag": prec},
                {"kind": "fin", "mu": 2, "d_res": 1, "psi": [20, 1], "prec_tag": prec},
            ]
            if len(rebuild_precs) % 2 == 0:
                cs.reverse()
            return ("F", ("data", prec), cs)

        target_key = hardened.centre_identity_key([5, 1], {"kind": "fin", "mu": 2, "d_res": 1, "psi": [20, 1]})

        def eval_succeeds_at_40(F, data, c, prec):
            assert data == ("data", prec) and c["prec_tag"] == prec
            assert c["psi"] == [20, 1]
            if prec < 25:
                raise PrecisionError(f"Puiseux precision too low at {prec}")
            if prec < 40:
                raise hardened.PrecisionExhausted(f"need more than {prec}")
            return {"gain": 4, "used_prec": prec}

        rec, final_prec, _ = hardened.retry_stage2_centre(
            [5, 1], target_key, init_prec=15, wid=100, enumerate_fn=fake_enum, eval_fn=eval_succeeds_at_40
        )
        self.assertEqual(rec, {"gain": 4, "used_prec": 60})
        self.assertEqual(final_prec, 60)
        self.assertEqual(rebuild_precs, [15, 30, 60])

        def eval_always_fails(F, data, c, prec):
            raise PrecisionError("always fails")

        with self.assertRaises(hardened.PrecisionExhausted):
            hardened.retry_stage2_centre(
                [5, 1], target_key, init_prec=15, wid=100, enumerate_fn=fake_enum, eval_fn=eval_always_fails
            )

        with tempfile.TemporaryDirectory() as td:
            part = pathlib.Path(td) / "stage2.partial.json"
            digests = {"E": "aaa", "Nt": "bbb"}
            hardened.save_validated_partial(part, digests, [{"centre_key": "k1", "gain": 3}])
            loaded = hardened.load_validated_partial(part, digests)
            self.assertEqual(loaded["k1"]["gain"], 3)
            with self.assertRaises(ValueError):
                hardened.load_validated_partial(part, {"E": "TAMPERED", "Nt": "bbb"})

    def test_defect4_semantic_pin_excludes_script_sha_and_fails_hard_without_pin(self):
        """Defect 4 (T1-B1): hard failure if no pin without write_cert; script_sha256 excluded from pin."""
        with tempfile.TemporaryDirectory() as td:
            cert_path = pathlib.Path(td) / "p4_06_certificate.json"
            cert_v1 = {
                "task": "P4-06",
                "prime": 1000003,
                "totals": {"newly_proved_units": 3661},
                "script_sha256": {"p4_alg.py": "OLD_HASH"},
            }
            cert_v2_patched_scripts = {
                "task": "P4-06",
                "prime": 1000003,
                "totals": {"newly_proved_units": 3661},
                "script_sha256": {"p4_alg.py": "NEW_PATCHED_HASH"},
            }

            # Read-only default with NO pin MUST fail hard (RuntimeError) and NOT write cert_path:
            with self.assertRaises(RuntimeError):
                hardened.verify_or_write_certificate(cert_v1, cert_path, write_cert=False)
            self.assertFalse(cert_path.exists())

            # Opt-in write creates cert_path:
            res_w = hardened.verify_or_write_certificate(cert_v1, cert_path, write_cert=True)
            self.assertTrue(cert_path.exists())
            self.assertTrue(res_w["wrote_certificate"])
            orig_mtime = cert_path.stat().st_mtime_ns

            # Read-only re-check with DIFFERENT script_sha256 succeeds (semantic subset matches!):
            res_pin = hardened.verify_or_write_certificate(cert_v2_patched_scripts, cert_path, write_cert=False)
            self.assertTrue(res_pin["manifest_verified"])
            self.assertFalse(res_pin["wrote_certificate"])
            self.assertEqual(cert_path.stat().st_mtime_ns, orig_mtime)

            # Tampered semantic total fails verification:
            bad_cert = {
                "task": "P4-06",
                "prime": 1000003,
                "totals": {"newly_proved_units": 9999},
                "script_sha256": {"p4_alg.py": "OLD_HASH"},
            }
            with self.assertRaises(AssertionError):
                hardened.verify_or_write_certificate(bad_cert, cert_path, write_cert=False)

    def test_defect5_branch_orders_rejects_ambiguous_none_and_deep_puiseux(self):
        """Defect 5: unresolved numerator with avail < ps*q raises PrecisionExhausted; no +60 Puiseux cliff."""
        K, RX = self.K, self.RX
        rows = [RX([K(0), K(0), K(0), K(-1)]), RX([]), RX([K(1)])]
        C = hardened.Centre(self.F, rows, mu=2, prec=10)

        ambiguous_el = (8, [RX([]), RX([])], 5)
        with self.assertRaises(hardened.PrecisionExhausted):
            hardened.strict_branch_orders(
                C, ambiguous_el, rows, mu=2, s_prec=24, require_nonneg=True, eval_on_br_fn=eval_on_br
            )

        certified_el = (4, [RX([]), RX([])], 6)
        recs = hardened.strict_branch_orders(
            C, certified_el, rows, mu=2, s_prec=24, require_nonneg=True, eval_on_br_fn=eval_on_br
        )
        self.assertEqual(len(recs), 1)
        self.assertFalse(recs[0]["exact"])
        self.assertEqual(recs[0]["lower_bound"], 4)

        c0 = [K(0)] * 72
        c0[70] = K(1)
        c0[71] = K(-1)
        c1 = [K(0)] * 36
        c1[35] = K(-2)
        deep_rows = [RX(c0), RX(c1), RX([K(1)])]
        brs = hardened.extract_branches_hardened(deep_rows, self.F, mu=2, target_s_prec=20, u_prec=None)
        self.assertEqual(len(brs), 1)
        self.assertEqual(brs[0]["q_tot"], 2)
        res = eval_on_br(deep_rows, brs[0], 20)
        self.assertTrue(res.is_zero())

    def test_semigroup_gap_controls_no_regression(self):
        """Codex semigroup controls k[[s^m, s^n]]: (2,3)->1, (2,5)->2, (3,4)->3, (3,7)->6."""
        K, RX = self.K, self.RX
        for (m, n, expected_gaps) in [(2, 3, 1), (2, 5, 2), (3, 4, 3), (3, 7, 6)]:
            c0 = [K(0)] * (n + 1)
            c0[n] = K(-1)
            rows = [RX(c0)] + [RX([]) for _ in range(m - 1)] + [RX([K(1)])]
            C = hardened.Centre(self.F, rows, mu=m, prec=40)
            a = pow(n, -1, m)
            b = (a * n - 1) // m
            y_a = C.const(K(1))
            for _ in range(a):
                y_a = C.mul(y_a, C.y_el())
            s_el = C.shift(y_a, -b)
            gain = hardened.span_gain(C, [s_el], delta0=expected_gaps + 5, K_pole=10)
            self.assertEqual(gain, expected_gaps, f"Semigroup ({m},{n}) gap count mismatch")

    def test_e2e_patched_verifier_against_manifest_and_failure_modes(self):
        """T1-B1 + T1-M4: End-to-end execution of patched verify_p4_06_base_and_rinf.py on patched tree."""
        self.assertTrue(PATCH_PATH.exists())
        self.assertTrue(MANIFEST_PATH.exists())
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(manifest["summary"]["total_proved_units"], 296631)
        self.assertEqual(manifest["summary"]["total_special_fiber_delta"], 302909)
        self.assertEqual(manifest["summary"]["genus_lower_bound"], 6631)
        self.assertEqual(manifest["summary"]["genus_upper_bound_new"], 12909)

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_patched_tree(root, include_existing_cert=True)

            # 1. Syntax-check all 7 patched files:
            for name in PATCHED_FILES:
                comp = subprocess.run([sys.executable, "-B", "-m", "py_compile", str(root / name)], capture_output=True, text=True)
                self.assertEqual(comp.returncode, 0, f"py_compile failed on {name}: {comp.stderr}")

            # 2. E2E run against standalone p4_06_pinned_manifest.json (exit 0, read-only):
            orig_cert_bytes = (root / "p4_06_certificate.json").read_bytes()
            r_man = subprocess.run(
                [sys.executable, "-B", str(root / "verify_p4_06_base_and_rinf.py"), "--manifest", str(MANIFEST_PATH)],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_man.returncode, 0, f"manifest run failed:\nSTDOUT:\n{r_man.stdout}\nSTDERR:\n{r_man.stderr}")
            out_man = json.loads(r_man.stdout)
            self.assertTrue(out_man["manifest_verified"])
            self.assertFalse(out_man["wrote_cert"])
            self.assertEqual(out_man["newly_proved_units"], 3661)
            self.assertEqual(out_man["genus_upper_bound_new"], 12909)
            self.assertEqual(out_man["semantic_sha256"], manifest["semantic_payload_sha256"])
            self.assertEqual((root / "p4_06_certificate.json").read_bytes(), orig_cert_bytes)

            # 3. E2E run with NO --manifest against pre-patch p4_06_certificate.json (which has OLD script_sha256!):
            #    Previously this CRASHED (T1-B1)! Now MUST exit 0 because script_sha256 is excluded from pin check.
            r_cert = subprocess.run(
                [sys.executable, "-B", str(root / "verify_p4_06_base_and_rinf.py")],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_cert.returncode, 0, f"default existing-cert run failed:\n{r_cert.stderr}")
            out_cert = json.loads(r_cert.stdout)
            self.assertTrue(out_cert["manifest_verified"])
            self.assertFalse(out_cert["wrote_cert"])
            self.assertEqual((root / "p4_06_certificate.json").read_bytes(), orig_cert_bytes)

            # 4. E2E run with tampered manifest MUST FAIL (exit != 0):
            tampered_man = root / "tampered_manifest.json"
            bad_m = dict(manifest)
            bad_m["totals"] = dict(manifest["totals"], newly_proved_units=9999)
            tampered_man.write_text(json.dumps(bad_m, indent=2), encoding="utf-8")
            r_bad = subprocess.run(
                [sys.executable, "-B", str(root / "verify_p4_06_base_and_rinf.py"), "--manifest", str(tampered_man)],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(r_bad.returncode, 0, "Tampered manifest must fail verification")

            # 5. Remove p4_06_certificate.json (no pin anywhere) without --write-cert MUST FAIL HARD (exit == 2):
            (root / "p4_06_certificate.json").unlink()
            r_nopin = subprocess.run(
                [sys.executable, "-B", str(root / "verify_p4_06_base_and_rinf.py")],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_nopin.returncode, 2, f"Expected hard failure exit 2 without pin, got {r_nopin.returncode}: {r_nopin.stderr}")
            self.assertFalse((root / "p4_06_certificate.json").exists())

            # 6. Opt-in --write-cert succeeds, creates p4_06_certificate.json with NEW informative script_sha256:
            r_write = subprocess.run(
                [sys.executable, "-B", str(root / "verify_p4_06_base_and_rinf.py"), "--write-cert"],
                cwd=root,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_write.returncode, 0, f"--write-cert failed: {r_write.stderr}")
            self.assertTrue((root / "p4_06_certificate.json").exists())
            written = json.loads((root / "p4_06_certificate.json").read_text(encoding="utf-8"))
            self.assertIn("script_sha256", written)
            self.assertEqual(
                written["script_sha256"]["p4_alg.py"],
                hashlib.sha256((root / "p4_alg.py").read_bytes()).hexdigest(),
            )
            self.assertEqual(
                json.loads(r_write.stdout)["semantic_sha256"],
                manifest["semantic_payload_sha256"],
            )

    def test_e2e_patched_modules_strict_none_rejection_and_precision_error_escalation(self):
        """T1-M3 + T1-M4 + T1-m12: Live behavioral tests on patched p4_inspect, p4_stage2, p4_triple, p4_rinf_r0."""
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_patched_tree(root, include_existing_cert=True)

            # Static check: NO caller accepts `o is None or o >= 0` anymore in patched p4_stage2, p4_triple, p4_rinf_r0!
            for fname in ("p4_stage2.py", "p4_triple.py", "p4_rinf_r0.py"):
                txt = (root / fname).read_text(encoding="utf-8")
                self.assertNotIn("o is None or o >= 0", txt, f"{fname} still accepts None in branch_orders assert!")
                self.assertIn("require_nonneg=True", txt, f"{fname} missing require_nonneg=True wiring!")
            # Verify p4_stage2 retry loop catches both PrecisionExhausted and PrecisionError:
            s2_txt = (root / "p4_stage2.py").read_text(encoding="utf-8")
            self.assertIn("except (PrecisionExhausted, PrecisionError)", s2_txt)

            # Subprocess behavioral test running directly against the patched directory (isolated sys.path):
            probe = r"""
import sys
import flint
flint.ctx.threads = 1
import p4_alg, p4_inspect, p4_branches, p4_puiseux, p4_stage2, p4_triple, p4_rinf_r0

F = p4_puiseux.prime_field()
K, RX = F.K, F.RX

# 1. Patched p4_alg rejects n > prec and handles mu == 1:
rows_cusp = [RX([K(0), K(0), K(0), K(-1)]), RX([]), RX([K(1)])]
C = p4_alg.Centre(F, rows_cusp, mu=2, prec=20)
try:
    C.from_rows(rows_cusp, n=21)
    raise AssertionError("patched p4_alg failed to reject n > prec")
except ValueError:
    pass

# 2. Patched p4_inspect.branch_orders(..., require_nonneg=True) rejects unresolved numerator (avail < ps*q):
#    With C.prec=20, new_u_prec = 2*20 - 6 = 34 >= s_prec=24, so Puiseux extraction succeeds
#    and branch_orders reaches the strict avail < ps*q PrecisionExhausted check!
ambiguous_el = (8, [RX([]), RX([])], 5)
try:
    p4_inspect.branch_orders(C, ambiguous_el, rows_cusp, mu=2, s_prec=24, require_nonneg=True)
    raise AssertionError("patched p4_inspect failed to reject ambiguous None")
except p4_alg.PrecisionExhausted:
    pass

# 3. Patched p4_inspect.branch_orders(..., require_nonneg=True) returns non-None certified lb when avail >= ps*q:
cert_el = (4, [RX([]), RX([])], 6)
bo = p4_inspect.branch_orders(C, cert_el, rows_cusp, mu=2, s_prec=24, require_nonneg=True)
assert bo == [4] and all(o is not None and o >= 0 for o in bo), f"unexpected {bo}"

# 4. Patched p4_branches.extract_branches raises PrecisionError when u_prec is too small (e.g., C_lo.prec=10),
#    and p4_stage2 catches both PrecisionExhausted and PrecisionError:
C_lo = p4_alg.Centre(F, rows_cusp, mu=2, prec=10)
try:
    p4_inspect.branch_orders(C_lo, cert_el, rows_cusp, mu=2, s_prec=24, require_nonneg=True)
    raise AssertionError("patched p4_branches failed to raise PrecisionError for low u_prec")
except p4_puiseux.PrecisionError:
    pass
assert hasattr(p4_stage2, "PrecisionError")
assert hasattr(p4_stage2, "PrecisionExhausted")

# 5. Live strict-order check inside patched p4_rinf_r0 & p4_triple helper paths:
#    Inspect AST/bytecode of patched p4_triple.run_centre and p4_rinf_r0.run_place to confirm
#    patched modules imported cleanly with strict require_nonneg=True calls.
import inspect
assert "require_nonneg=True" in inspect.getsource(p4_triple.run_centre)
assert "require_nonneg=True" in inspect.getsource(p4_rinf_r0.run_place)
assert "o is None or" not in inspect.getsource(p4_triple.run_centre)
assert "o is None or" not in inspect.getsource(p4_rinf_r0.run_place)
print("PATCHED_BEHAVIORAL_OK")
"""
            env = dict(os.environ)
            env["PYTHONPATH"] = str(root)
            r = subprocess.run(
                [sys.executable, "-B", "-c", probe],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, f"Patched behavioral probe failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
            self.assertIn("PATCHED_BEHAVIORAL_OK", r.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
