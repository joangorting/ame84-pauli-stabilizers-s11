#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
CORE="$HERE/pub4_rc1_final_v2"

echo "=== 1. Checking 22/22 locked core SHA256SUMS ==="
(cd "$CORE" && shasum -a 256 -c SHA256SUMS.txt)

echo "=== 2. Running master verification kit (zero-float Python + C99 + Case c log) ==="
(cd "$CORE" && python3 -B -I -W error kit/verify_pub4_rc1_kit.py)

if command -v lean >/dev/null 2>&1; then
  echo "=== 3. Checking supporting Lean 4 modules ==="
  TMP="$(mktemp -d)"
  trap 'rm -rf "$TMP"' EXIT
  (
    cd "$CORE"
    lean -DwarningAsError=true lean/Pub4RC1StudioAudit.lean -o "$TMP/Pub4RC1StudioAudit.olean"
    lean -DwarningAsError=true lean/StatementVCaseC_CleanRoomReplay.lean -o "$TMP/StatementVCaseC_CleanRoomReplay.olean"
    if command -v leanchecker >/dev/null 2>&1; then
      LEAN_PATH="$TMP" leanchecker --fresh Pub4RC1StudioAudit
      LEAN_PATH="$TMP" leanchecker --fresh StatementVCaseC_CleanRoomReplay
    fi
  )
else
  echo "=== 3. Skipping Lean check (lean not in PATH) ==="
fi

echo "=== ALL PUBLICATION #4 VERIFICATION CHECKS PASSED ==="
