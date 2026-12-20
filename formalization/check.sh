#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "$*" in
  --clean|--sources-only|"") ;;
  *) printf 'usage %s [--clean|--sources-only]\n' "$0" >&2; exit 2 ;;
esac

python3 vendor/check.py
# grep returns 1 only for a clean scan. Read errors must also stop the build.
reject_matches() {
  if grep -rnE --include='*.lean' "$@"; then
    printf 'Disallowed proof mechanism found.\n' >&2
    exit 1
  else
    local status=$?
    if (( status != 1 )); then exit "$status"; fi
  fi
}
reject_matches '\b(sorry|sorryAx|admit|native_decide|unsafe|implemented_by|opaque|run_tac|extern)\b' \
  CrossZero CrossZero.lean vendor/FourCycles Audit.lean reports/Dependencies.lean
# The two audit programs use run_cmd outside the proof libraries.
reject_matches '\b(axiom|run_cmd)\b' CrossZero CrossZero.lean vendor/FourCycles

if [[ ${1:-} == --sources-only ]]; then exit 0; fi
if [[ ${1:-} == --clean ]]; then lake clean CrossZero; fi
lake build CrossZero
lake env lean Audit.lean
# Check the kernel reference paths from main_theorems to all six proofs.
lake env lean reports/Dependencies.lean
lake env leanchecker --fresh --verbose CrossZero
printf 'CrossZero compiled, axiom and dependency audits passed, fresh kernel replay passed.\n'
