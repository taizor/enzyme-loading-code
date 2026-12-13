"""Negative tests of the two formula audits (v2.31, external audit Priority D): review/audit/threshold_forms.py (the forms of
Theorem 25 as printed, against lib/h1 and lib/domains on 3,000 paths) and review/audit/table1_thresholds.py (Table 1 against
the closed forms of Theorems 13 and 14). The undamaged runs must exit 0 with PASS; each damage must exit 1 with FAIL and the
message that names it. A crash, a timeout or an exit 0 is never a rejection.

    python3 review/tests/test_audit.py
"""
import os, subprocess, sys
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TF = os.path.join(R, 'audit', 'threshold_forms.py')
T1 = os.path.join(R, 'audit', 'table1_thresholds.py')
CASES = [
    (TF, ['--damage', 'delta'], 'form 0: expected (lib)', 'the rule delta_i without the term -1'),
    (TF, ['--damage', 'beta'], 'form 0: expected (lib)', 'a wrong linear coefficient of the first form'),
    (TF, ['--damage', 'drop'], 'form L: expected (lib)', 'a last form missing from the printed set'),
    (TF, ['--damage', 'empty'], '0 paths compared, 3000 expected', 'an empty comparison'),
    (TF, ['--damage', 'short'], '2999 paths compared, 3000 expected', 'one path missing'),
    (T1, ['--damage', 'lambda'], 'TABLE1-THRESHOLDS: FAIL', 'a wrong lambda* (dual -> single, all directions)'),
    (T1, ['--damage', 'a'], 'TABLE1-THRESHOLDS: FAIL', 'a wrong critical constant a'),
    (T1, ['--damage', 'drop'], '5 rows of Table 1 checked, 6 expected', 'a missing row'),
    (T1, ['--damage', 'empty'], '0 rows of Table 1 checked, 6 expected', 'an empty table'),
]


def run(script, args):
    p = subprocess.run([sys.executable, script] + args, capture_output=True, text=True, timeout=1800)
    return p.returncode, p.stdout + p.stderr


if __name__ == '__main__':
    ok = True
    for script, tag in ((TF, 'THRESHOLD-FORMS: PASS'), (T1, 'TABLE1-THRESHOLDS: PASS')):
        rc, out = run(script, [])
        good = rc == 0 and tag in out
        print(('PASS (undamaged)  ' if good else 'FAIL (undamaged)  ') + os.path.basename(script))
        ok &= good
    nrej = 0
    for script, args, msg, name in CASES:
        try:
            rc, out = run(script, args)
            hit = rc == 1 and msg in out and 'FAIL' in out
        except Exception as e:                     # a crash or a timeout is not a rejection
            hit, out = False, repr(e)
        print(('REJECTED (ok)  ' if hit else 'NOT REJECTED  ') + os.path.basename(script) + ': ' + name)
        nrej += hit
    print(f'{nrej} of {len(CASES)} damaged audits rejected')
    sys.exit(0 if ok and nrej == len(CASES) else 1)
