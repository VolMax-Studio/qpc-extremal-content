#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake build
lake env lean checks/THEOREM_SIGNATURE_AUDIT_S16.lean
lake env lean checks/SHARPNESS_CONTROLS_S16.lean
sweep_log="$(mktemp)"
trap 'rm -f "$sweep_log"' EXIT
lake env lean checks/REVIEW_SWEEP_S16.lean | tee "$sweep_log"
grep -Fx "constants checked: 673" "$sweep_log"
grep -Fx "constants with non-standard axioms: 0" "$sweep_log"
lake env lean checks/PublicAudit.lean
sha256sum -c SHA256SUMS
