"""The verification ledger: the state of every proof obligation (writes review/LEDGER.tsv).

Sources, in this order of strength:
  - review/out/ledger_*.json, written by the independent verifiers in the last run of verify.py --certificates
    (INDEPENDENT_CERTIFICATE_VERIFIED, INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED, ANALYTIC_PROOF);
  - logs of checks.tsv rows rerun from scratch in a release check (reference_logs/release_check*/):
    ORIGINAL_REPRODUCTION_ONLY (the original programs, rerun);
  - otherwise REFERENCE_LOG_ONLY (only the logs of the original runs).
A row of checks.tsv that is numerical (PROOF_MAP.tsv) is not a proof obligation and is listed as such.
Nothing is marked verified unless a log or a verifier output of this archive says so.
Usage: python3 review/ledger.py   (after python3 review/verify.py --certificates)
"""
import csv, glob, io, json, os, re

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R_ = os.path.join(HERE, 'review')
rows = []
for f in sorted(glob.glob(os.path.join(R_, 'out', 'ledger_*.json'))):
    for e in json.load(open(f)):
        rows.append((e['id'], e['status'], 'independent verifier: ' + os.path.basename(f)[7:-5], e['what']))
rerun = {}
for d in sorted(glob.glob(os.path.join(HERE, 'reference_logs', 'release_check*'))):
    for f in glob.glob(os.path.join(d, '**', '*.log'), recursive=True):
        rerun.setdefault(os.path.basename(f)[:-4], os.path.relpath(d, HERE))
pm = list(csv.DictReader(io.StringIO(open(os.path.join(R_, 'PROOF_MAP.tsv')).read()), delimiter='\t'))
for r in pm:
    if r['kind'] == 'numerical':
        st, src = 'NUMERICAL_CHECK (not a proof obligation)', rerun.get(r['id'], 'reference_logs/original_runs')
    elif r['kind'] in ('build', 'test'):
        st, src = ('BUILD_STEP' if r['kind'] == 'build' else 'DRIVER_TEST'), rerun.get(r['id'], '')
    elif r['id'] in rerun:
        st, src = 'ORIGINAL_REPRODUCTION_ONLY', rerun[r['id']]
    else:
        st, src = 'REFERENCE_LOG_ONLY', 'reference_logs/original_runs'
        if r['id'] in ('P144', 'P145'):
            src += '; parity classes even/even and odd/odd rerun with the final drivers (reference_logs/release_check_1130)'
    rows.append(('row:' + r['id'], st, src, r['results']))
with open(os.path.join(R_, 'LEDGER.tsv'), 'w') as f:
    f.write('obligation\tstatus\tsource\tdescription\n')
    for r in rows:
        f.write('\t'.join(x.replace('\t', ' ') for x in r) + '\n')
cnt = {}
for r in rows:
    cnt[r[1]] = cnt.get(r[1], 0) + 1
proof = [r for r in rows if not r[1].startswith(('NUMERICAL', 'BUILD', 'DRIVER'))]
indep = [r for r in proof if r[1].startswith('INDEPENDENT') or r[1] == 'ANALYTIC_PROOF']
print('LEDGER.tsv:', cnt)
print(f'proof obligations: {len(proof)}; independently verified or by hand: {len(indep)}; '
      f'the others rest on the original programs (rerun or logged). Overall: NOT ALL INDEPENDENTLY VERIFIED')
