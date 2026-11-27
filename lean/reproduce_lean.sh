#!/usr/bin/env bash
# Portable reproduction procedure for lean/DVRConductorNoGoingUp.lean
# and optional independent external checking of the shipped lean/DVRConductorNoGoingUp.export.gz.
#
# Prerequisites:
#   - elan (https://github.com/leanprover/elan) for pinned leanprover/lean4:v4.33.1
#   - Optional external checkers built from their upstream repositories:
#       * lean4export commit 15f6055e299ad5b89345e533cc2192f4cc00f659 (https://github.com/leanprover/lean4export)
#       * con-leche (https://github.com/leanprover/con-leche)
#       * con-ron   (https://github.com/leanprover/con-ron)
#       * nanoda_bin (https://github.com/ammkrn/nanoda_lib)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RELEASE_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
WORKDIR_RAW="${1:-${TMPDIR:-/tmp}/paper4_lean_repro}"

mkdir -p "${WORKDIR_RAW}"
WORKDIR="$(cd "${WORKDIR_RAW}" && pwd)"

cp "${SCRIPT_DIR}/lean-toolchain" "${SCRIPT_DIR}/lakefile.toml" "${SCRIPT_DIR}/lake-manifest.json" "${WORKDIR}/"
cp "${SCRIPT_DIR}/DVRConductorNoGoingUp.lean" "${WORKDIR}/"

echo "== 1. Verify shipped Lean source, .olean, .export.gz, and decompressed .export SHA-256 digests =="
(
  cd "${SCRIPT_DIR}"
  sha256sum -c - <<'EOF'
c8a4c67791a980646f16317c2537287c4bc1af869b37e179e88548243b3217cc  DVRConductorNoGoingUp.lean
1c739996bd1be6480133bf2014041b5df4f0de53adaa94fe4a26e84df33a1557  DVRConductorNoGoingUp.olean
f4180f3644f0576c2a539c8ac564edcd2656be51367095ef67371f2f6be0596c  DVRConductorNoGoingUp.export.gz
EOF
)

gzip -dc "${SCRIPT_DIR}/DVRConductorNoGoingUp.export.gz" > "${WORKDIR}/DVRConductorNoGoingUp.export"
(
  cd "${WORKDIR}"
  sha256sum -c - <<'EOF'
62b212ec2b989c5082195ac68d6dca8605f9f7ace0a202801fae7611090eccbe  DVRConductorNoGoingUp.export
EOF
)

echo "== 2. Rebuild DVRConductorNoGoingUp.lean with pinned Lean 4.33.1 + Mathlib 0df444a360ea =="
pushd "${WORKDIR}" >/dev/null
lake exe cache get || true
lake build DVRConductorNoGoingUp
lake env leanchecker DVRConductorNoGoingUp

echo "== 3. Optional external verification of the shipped decompressed NDJSON export stream =="
# Note: con-leche, con-ron, and nanoda_bin below check the shipped, SHA-256-verified
# export stream decompressed in step 1 (not a freshly re-exported stream from step 2,
# unless you additionally run lean4export against the newly built .olean).
if command -v con-leche >/dev/null 2>&1; then
  con-leche --verified "${WORKDIR}/DVRConductorNoGoingUp.export"
fi
if command -v con-ron >/dev/null 2>&1; then
  con-ron --verified "${WORKDIR}/DVRConductorNoGoingUp.export"
fi
if command -v nanoda_bin >/dev/null 2>&1; then
  cp "${RELEASE_ROOT}/receipts/nanoda_DVRConductorNoGoingUp_portable.json" "${WORKDIR}/nanoda_cfg.json"
  nanoda_bin "${WORKDIR}/nanoda_cfg.json"
fi
popd >/dev/null
echo "Done."
