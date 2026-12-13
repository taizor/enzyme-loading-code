"""Build NEGATIVE_TEST_AUDIT.tsv for the five core negative tests from their CASES, the v2.30 logs and file hashes."""
import hashlib, importlib.util, inspect, os, re, sys
R = sys.argv[1]            # review/ of the tested tree (db72240 archive)
LOGS = sys.argv[2]         # folder with <test>.log and tests.log
OUT = sys.argv[3]
TESTS = ['test_core_b23', 'test_core_s1', 'test_core_d23', 'test_core_t1', 'test_core_t23']
PAST = {'test_core_b23': 'v2.12: 11/11 rejected (BENCHMARKS_v2.12.md)',
        'test_core_s1': 'v2.12: 16/18, the two corrected cases rejected on rerun (BENCHMARKS_v2.12.md)',
        'test_core_d23': 'v2.9: 14 cases (BENCHMARKS_v2.9.md); later additions per test file',
        'test_core_t1': 'v2.11: 17/17 rejected (BENCHMARKS_v2.11.md)',
        'test_core_t23': 'v2.11: 12/12, v2.12: +1 rejected (BENCHMARKS_v2.11/2.12.md)'}
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else 'MISSING'
sys.path.insert(0, os.path.join(R, 'tests'))
tl = open(os.path.join(LOGS, 'tests.log')).read()
rows = ['test\tcase\tdescription\tverifier\tverifier_args\tdamage_kind\tdamaged_file\texpected_message\trejection_condition\tresult_v2.30\ttest_exit\ttest_seconds\tpast_result\tsha256_test\tsha256_verifier\tsha256_damaged_file_original']
COND = 'exit != 0 and VerificationError in output and expected message in output and (source damage) damaged lines executed; timeouts are not rejections'
tot = {}
for t in TESTS:
    spec = importlib.util.spec_from_file_location(t, os.path.join(R, 'tests', t + '.py')); m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    src = open(os.path.join(R, 'tests', t + '.py')).read()
    mv = re.search(r"main\('([^']+)'", src)
    ver0 = mv.group(1) if mv else ('verify_core_d23.py' if t == 'test_core_d23' else None)
    log = open(os.path.join(LOGS, t + '.log')).read() if os.path.exists(os.path.join(LOGS, t + '.log')) else ''
    res = {}
    for line in log.splitlines():
        mm = re.match(r'(REJECTED \(ok\)|NOT REJECTED|NOT EXERCISED)  (.*)$', line)
        if mm: res[mm.group(2)] = mm.group(1)
    em = re.search(rf'^{t} EXIT (\d+) SECONDS (\d+)', tl, re.M)
    ex, secs = (em.group(1), em.group(2)) if em else ('not run', '')
    tot[t] = (len(m.CASES), sum(v == 'REJECTED (ok)' for v in res.values()), ex, secs)
    for k, case in enumerate(m.CASES, 1):
        if t == 'test_core_s1':
            ver, (desc, args, dmg, msg) = case
        else:
            ver = ver0; desc, args, dmg, msg = case
        cv = inspect.getclosurevars(dmg).nonlocals
        if t == 'test_core_d23' and 'fn' not in cv:
            kind, f = 'source (lib; harness v2.9 without the exercise probe)', os.path.join('lib', cv['fname'])
        elif t == 'test_core_d23':
            kind, f = 'data', cv['fname']
        elif 'fname' in cv and 'where' in cv:
            kind, f = ('source (' + cv['where'] + ')'), os.path.join(cv['where'], cv['fname'])
        elif 'fname' in cv:
            kind, f = 'data', cv['fname']
        else:
            kind, f = 'other', '?'
        rows.append('\t'.join([t, str(k), desc, ver, ' '.join(args), kind, f, msg, COND, res.get(desc, 'NO RESULT'), ex, secs,
                               PAST[t], sha(os.path.join(R, 'tests', t + '.py')), sha(os.path.join(R, 'verifiers', ver)),
                               sha(os.path.join(R, f)) if f != '?' else '-']))
open(OUT, 'w').write('\n'.join(rows) + '\n')
for t, v in tot.items(): print(t, 'cases', v[0], 'rejected', v[1], 'exit', v[2], 'seconds', v[3])
