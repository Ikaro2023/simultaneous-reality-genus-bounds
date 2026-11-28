#!/usr/bin/env python3
"""Universal 5-Checker Verification Suite for standalone Lean 4.33.1 modules:
  1. lean.exe (official kernel)
  2. leanchecker.exe (external replay)
  3. lean4export.exe (kernel term export)
  4. con-leche.exe --verified (Rust checker)
  5. con-ron.exe --verified (second Rust checker)
  6. nanoda_bin.exe (third Rust checker with strict 3-axiom permit list)
Usage:
  python verify_lean5.py <work_dir> <ModuleName> <target1> [target2 ...]
"""
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_SYSROOT = Path(os.environ.get("LEAN_SYSROOT", str(HERE)))
V4331_BIN = Path(os.environ.get("LEAN_BIN_DIR", str(LEAN_SYSROOT / "bin")))
CHECKERS_BIN = Path(os.environ.get("LEAN_CHECKERS_BIN", str(V4331_BIN)))
LEAN4EXPORT = Path(os.environ.get("LEAN4EXPORT_BIN", str(CHECKERS_BIN / "lean4export")))

PKGS_DIR = Path(os.environ.get("LEAN_PACKAGES_DIR", str(HERE / ".lake" / "packages")))
PKG_LIBS = (
    [
        d / ".lake" / "build" / "lib" / "lean"
        for d in sorted(PKGS_DIR.iterdir())
        if d.is_dir() and (d / ".lake" / "build" / "lib" / "lean").exists()
    ]
    if PKGS_DIR.is_dir()
    else []
)
EXTRA_LEAN_LIBS = [
    Path(p) for p in os.environ.get("LEAN_EXTRA_LIBS", "").split(os.pathsep) if p
]
EXE = ".exe" if os.name == "nt" else ""


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_step(cmd, cwd, env, stdout_file=None):
    t0 = time.time()
    if stdout_file is not None:
        with stdout_file.open("wb") as fout:
            res = subprocess.run(
                [str(c) for c in cmd], cwd=str(cwd), env=env, stdout=fout, stderr=subprocess.PIPE
            )
        out_s = f"<written to {stdout_file.name}>"
    else:
        res = subprocess.run(
            [str(c) for c in cmd],
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        out_s = res.stdout
    err_s = res.stderr.decode("utf-8", errors="replace") if isinstance(res.stderr, bytes) else res.stderr
    return {"exit": res.returncode, "sec": round(time.time() - t0, 3), "stdout": out_s, "stderr": err_s}


def main():
    if len(sys.argv) < 4:
        print("Usage: verify_lean5.py <work_dir> <ModuleName> <target1> [target2 ...]", file=sys.stderr)
        sys.exit(2)

    work_dir = Path(sys.argv[1]).resolve()
    mod = sys.argv[2]
    targets = sys.argv[3:]

    extra_roots = []
    if "--extra-path" in targets:
        idx = targets.index("--extra-path")
        extra_roots = [Path(p) for p in targets[idx + 1].split(";") if p]
        targets = targets[:idx] + targets[idx + 2 :]

    env = dict(os.environ)
    env["LEAN_SYSROOT"] = str(LEAN_SYSROOT)
    env["LEAN_PATH"] = os.pathsep.join(
        str(p) for p in [work_dir] + extra_roots + EXTRA_LEAN_LIBS + PKG_LIBS
    )
    env["PATH"] = str(V4331_BIN) + os.pathsep + env.get("PATH", "")

    src = work_dir / f"{mod}.lean"
    out = work_dir / f"{mod}.olean"
    receipt = {"module": mod, "targets": targets}

    r1 = run_step([V4331_BIN / f"lean{EXE}", f"--root={work_dir}", "-o", out, src], work_dir, env)
    print(f"[{mod}] lean: exit={r1['exit']} ({r1['sec']}s)", flush=True)
    if r1["stdout"].strip():
        print(r1["stdout"].strip()[:2000], flush=True)
    if r1["stderr"].strip():
        print("STDERR:", r1["stderr"].strip()[:1000], flush=True)
    receipt["lean"] = r1
    if r1["exit"] != 0:
        (work_dir / f"{mod}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        sys.exit(1)

    r2 = run_step([V4331_BIN / f"leanchecker{EXE}", mod], work_dir, env)
    print(f"[{mod}] leanchecker: exit={r2['exit']} ({r2['sec']}s)", flush=True)
    receipt["leanchecker"] = r2
    if r2["exit"] != 0:
        (work_dir / f"{mod}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        sys.exit(1)

    exp_file = work_dir / f"{mod}.export"
    r3 = run_step([LEAN4EXPORT, mod, "--"] + targets, work_dir, env, stdout_file=exp_file)
    print(f"[{mod}] lean4export: exit={r3['exit']} ({r3['sec']}s) size={exp_file.stat().st_size:,} B", flush=True)
    receipt["export"] = {**r3, "bytes": exp_file.stat().st_size, "sha256": sha256_file(exp_file)}
    if r3["exit"] != 0:
        (work_dir / f"{mod}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        sys.exit(1)

    env_chk = dict(os.environ)
    env_chk["PATH"] = str(CHECKERS_BIN) + os.pathsep + env_chk.get("PATH", "")

    nanoda_cfg = work_dir / f"nanoda_{mod}.json"
    nanoda_cfg.write_text(
        json.dumps(
            {
                "export_file_path": exp_file.name,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
                "pp_to_stdout": False,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    all_ok = True
    for name, cmd in [
        ("con_leche_verified", [CHECKERS_BIN / f"con-leche{EXE}", "--verified", exp_file]),
        ("con_ron_verified", [CHECKERS_BIN / f"con-ron{EXE}", "--verified", exp_file]),
        ("nanoda_bin", [CHECKERS_BIN / f"nanoda_bin{EXE}", nanoda_cfg]),
    ]:
        rk = run_step(cmd, work_dir, env_chk)
        print(
            f"[{mod}] {name}: exit={rk['exit']} ({rk['sec']}s) out={rk['stdout'].strip()[:140]} err={rk['stderr'].strip()[:140]}",
            flush=True,
        )
        receipt[name] = rk
        if rk["exit"] != 0:
            all_ok = False

    receipt["source_lines"] = len(src.read_text(encoding="utf-8").splitlines())
    receipt["source_sha256"] = sha256_file(src)
    receipt["olean_sha256"] = sha256_file(out)
    receipt["all_five_passed"] = all_ok
    out_json = work_dir / f"{mod}_VERIFICATION.json"
    out_json.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"[{mod}] Wrote {out_json.name} (ALL_5_PASSED={all_ok})", flush=True)
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
