#!/usr/bin/env bash
# Check the exported proof main.export (or main.export.xz) of EL.main and of everything it uses, Mathlib included, with nanoda.
# Neither Mathlib nor the sources are needed.  nanoda accepts an empty file, so the theorem and the number of declarations are checked, too.
set -u
cd "$(dirname "$0")"
[ -f main.export ] || xz -dk main.export.xz || exit 1
N=$(command -v nanoda_bin || echo "$(lean --print-prefix 2>/dev/null)/bin/nanoda_bin")
OUT=$("$N" audit/nanoda.json 2>&1); RC=$?
echo "$OUT" | grep -E '^theorem EL.main|^axiom|^Checked|rror'
[ $RC = 0 ] && echo "$OUT" | grep -qxF 'theorem EL.main : EL.Statement.All := _' && [ "$(echo "$OUT" | sed -n 's/^Checked \([0-9]*\) .*no .*errors.*/\1/p')" -gt 30000 ] \
  && echo "second kernel: PASS" || { echo "second kernel: FAIL"; exit 1; }
