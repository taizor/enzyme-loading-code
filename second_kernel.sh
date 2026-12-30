#!/usr/bin/env bash
# Check the exported proofs of EL.main (main.export) and EL.graphs (graphs.export), and everything they use, Mathlib included, with nanoda.
# Neither Mathlib nor the sources are needed.  An export can be given as .xz; one that is not there is skipped, but at least one is required.
# nanoda accepts an empty file, so the theorem and the number of declarations are checked, too.
set -u
cd "$(dirname "$0")"
N=$(command -v nanoda_bin || echo "$(lean --print-prefix 2>/dev/null)/bin/nanoda_bin")
DONE=0; BAD=0
check() {  # export file, configuration, theorem, statement
  [ -f "$1" ] || { [ -f "$1.xz" ] && xz -dk "$1.xz"; } || { echo "not there: $1 (skipped)"; return; }
  local OUT RC; OUT=$("$N" "$2" 2>&1); RC=$?
  echo "$OUT" | grep -E "^theorem $3|^axiom|^Checked|rror"
  if [ $RC = 0 ] && echo "$OUT" | grep -qxF "theorem $3 : $4 := _" && [ "$(echo "$OUT" | sed -n 's/^Checked \([0-9]*\) .*no .*errors.*/\1/p')" -gt 30000 ]
  then echo "second kernel, $3: PASS"; DONE=$((DONE+1)); else echo "second kernel, $3: FAIL"; BAD=1; fi
}
check main.export audit/nanoda.json EL.main EL.Statement.All
check graphs.export audit/nanoda_graphs.json EL.graphs EL.Statement.Graphs
[ $BAD = 0 ] && [ $DONE -ge "${NEED:-1}" ] || { echo "second kernel: FAIL"; exit 1; }
