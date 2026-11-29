#!/bin/bash
# kind (c), b = 1, j >= 2: the five open configurations, split by the largest prefix size h and by c.  Logs diag_d/transGp_*.log
set -eo pipefail   # stop at the first failing step (also when started on its own)
cd "$(dirname "$0")"
{
while read cfg; do
  jp=$(echo "$cfg" | sed 's/.*JPAR=\([a-z]*\).*/\1/')
  if [ $jp = even ]; then hp1=odd; fams="Ev Eo"; else hp1=even; fams="Ov Oo"; fi
  for hp in odd even; do echo "$cfg PREH=1 HPAR=$hp HMIN=3"; for cs in CFIX=1 CMIN=2; do echo "$cfg PREH=1 HPAR=$hp HFIX=2 $cs"; done; done
  for fm in $fams; do for vv in R1V0=1 R1VMIN=1; do for cs in CFIX=1 CMIN=2; do echo "$cfg PREH=1 HPAR=$hp1 HFIX=1 R2EMPTY=1 R1ST=$fm $vv $cs"; done; done; done
done < diag_d/preh_cases.txt
} | xargs -P 2 -I{} sh -c "env {} KIND=c python3 -u ksp_transG.py > diag_d/transGp_\$(echo '{}' | tr ' =' '_-').log 2>&1"
echo done
