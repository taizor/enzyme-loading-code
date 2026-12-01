"""Negative tests of the shared-enzyme verifier (review/verifiers/verify_shared.py), v2.6.

    python3 review/tests/test_shared.py
Each case copies the verifier, its library and certificate to a temporary folder, damages one thing and requires a
deliberate rejection (VerificationError with the expected message, no verdict).
"""
import json, os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ('shared.py', 'compose.py', 'modkernel.py', 'qsqrt.py', 'exact.py')
CASES = []


def case(name, only, expect, lib=None, cert=None):
    CASES.append((name, only, expect, lib, cert))


def plan_edit(key, fn):
    def f(c): fn(c['cases'][key]['plan'])
    return f


def swapc(a, b):
    def f(c): c['cases'][a], c['cases'][b] = c['cases'][b], c['cases'][a]
    return f


case('a complex of the shared phosphatase left out of the loading sum', 'parallelP/none', 'coefficients differ',
     lib=('shared.py', "W * sum((gen(ctx, f'x_{c}') for c in net.cpl if c.split(':')[0] == s), zero)",
          "W * sum((gen(ctx, f'x_{c}') for c in net.cpl[:-1] if c.split(':')[0] == s), zero)"))
case('loading summed over one family only (wrong sum for a shared enzyme)', 'sibP/none', 'coefficients differ',
     lib=('shared.py', "for c in net.cpl if c.split(':')[0] == s), zero))",
          "for c in net.cpl if c.split(':')[0] == s and c.split(':')[1][0] == net.cpl[0].split(':')[1][0]), zero))"))
case('a route of the shared phosphatase missing from the motif', 'parallelP/none', 'header',
     lib=('shared.py', "('E2', 'C', 'Cp'), ('P', 'Cp', 'C')]),", "('E2', 'C', 'Cp'), ('E3', 'Cp', 'C')]),"))
case('clamped and standalone certificates exchanged', 'sharedPdd/E1', 'header', cert=swapc('sharedPdd/none', 'sharedPdd/E1'))
case('a flux-direction pattern missing from the certificate', 'sharedP31/none', 'plan',
     cert=plan_edit('sharedP31/none', lambda p: p.pop(3)))
case('a flux-direction pattern duplicated in the certificate', 'sharedP31/none', 'plan',
     cert=plan_edit('sharedP31/none', lambda p: p.__setitem__(3, dict(p[2]))))
case('a fully reversed pattern classed with the 14 (W = 7)', 'sharedP31/none', 'plan',
     cert=plan_edit('sharedP31/none', lambda p: p[-1].__setitem__('W', '7')))
case('W = 7 and W = 3 + sqrt 19 exchanged in the rule (the verifier derives its own plan)', 'sharedP31/none', 'plan',
     lib=('shared.py', "QS(3, 1) if all(pat[i] == -1 for i in up) else 7", "7 if all(pat[i] == -1 for i in up) else QS(3, 1)"),
     cert=plan_edit('sharedP31/none', lambda p: [q.__setitem__('W', '7' if q['W'] != '7' else '3 + 1*sqrt(19)') for q in p]))
case('sign in Q(sqrt 19) decided the wrong way for mixed signs', 'parallelP/none', 'sign of',
     lib=('qsqrt.py', "return sa if t > 0 else (sb if t < 0 else 0)", "return sb if t > 0 else (sa if t < 0 else 0)"))
case('rank-one structure broken (a complex row with alpha in two places)', 'parallelP/none', 'VerificationError',
     lib=('compose.py', "rows[c] = enz(e) + self.al[c] * rows[s] + (1 - self.al[c]) * rows[q]",
          "rows[c] = enz(e) + self.al[c] * rows[s] + (1 - self.al[c]) * self.al[c] * rows[q]"))
case('sign normalization altered (kappa without (-1)^r; sibP has r = 9)', 'sibP/none', 'kappa',
     lib=('compose.py', "target = ctx.from_dict({(0,) * len(ctx.names()): (-1) ** net.r})",
          "target = ctx.from_dict({(0,) * len(ctx.names()): 1})"))
case('a coefficient altered (certificate hash of another table)', 'sibP/none', 'coefficients differ',
     cert=lambda c: c['cases']['sibP/none'].__setitem__('sha256', c['cases']['parallelP/none']['sha256']))
case('a stale certificate (an extra case of an older version)', 'parallelP/none', 'unexpected cases',
     cert=lambda c: c['cases'].__setitem__('sharedP31/K', dict(c['cases']['sharedP31/none'])))
case('a zero set altered', 'sibP/none', 'zero set', cert=plan_edit('sibP/none', lambda p: p[0]['zero'].pop()))


def run(only, lib, cert):
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'certificates'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_shared.py'), os.path.join(T, 'verifiers'))
        for f in LIBS:
            shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        c = json.load(open(os.path.join(R_, 'certificates', 'shared.json')))
        if cert:
            cert(c)
        json.dump(c, open(os.path.join(T, 'certificates', 'shared.json'), 'w'))
        if lib:
            p = os.path.join(T, 'lib', lib[0]); s = open(p).read()
            assert lib[1] in s, f'test setup: {lib[1][:60]}'
            open(p, 'w').write(s.replace(lib[1], lib[2]))
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_shared.py'), '--only', only],
                           capture_output=True, text=True, timeout=900)
        return r.returncode, r.stdout + r.stderr
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    for name, only, expect, lib, cert in CASES:
        rc, out = run(only, lib, cert)
        ok = rc != 0 and 'VerificationError' in out and expect in out and 'VERIFIED' not in out
        bad += not ok
        print('PASS' if ok else 'FAIL', name, '|', (out.strip().splitlines() or [''])[-1][-130:], flush=True)
    rc, out = run('parallelP/none,sibP/none', None, None)
    ok = rc == 0 and 'PARTIAL CHECK PASSED' in out and 'VERIFIED' not in out
    bad += not ok
    print('PASS' if ok else 'FAIL', 'control: undamaged copy accepted, partial run gives no verdict')
    print(f'{len(CASES) + 1 - bad} of {len(CASES) + 1} shared-motif tests passed')
    sys.exit(1 if bad else 0)
