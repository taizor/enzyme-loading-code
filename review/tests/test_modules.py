"""Negative tests of the module verifier (review/verifiers/verify_modules.py), Phase B.

    python3 review/tests/test_modules.py
Each case copies the verifier, its library and its certificate to a temporary folder, damages one thing, runs the
verifier on a few modes (--only, which never writes a verdict) and requires a deliberate rejection.
"""
import json, os, shutil, subprocess, sys, tempfile

R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cases = []


def case(name, only='conv1/none', lib=None, cert=None, expect=''):
    cases.append((name, only, lib, cert, expect))


def drop(key):
    def f(c): del c['modules'][key]
    return f


def add(key):
    def f(c): c['modules'][key] = dict(c['modules']['conv1/none'])
    return f


def edit_coef(key, fn):
    def f(c):
        t = c['modules'][key]['coefficients']; m = sorted(t)[0]; t[m] = fn(t[m])
    return f


def swap(a, b):
    def f(c): c['modules'][a], c['modules'][b] = c['modules'][b], c['modules'][a]
    return f


def edit_min(key):
    def f(c):
        t = c['modules'][key]['minimum']; m = sorted(t)[0]; t[m] = str(int(t[m]) + 1)
    return f


case('a mode missing from the certificate', cert=drop('prime/Kb'), expect='expected cases missing')
case('an extra mode in the certificate', cert=add('conv1/P'), expect='unexpected cases')
case('one coefficient altered', cert=edit_coef('conv1/none', lambda p: '2*' + p if not p.startswith('2*') else p[2:]),
     expect='cases differ')
case('one coefficient with its sign flipped', cert=edit_coef('conv1/none', lambda p: '-(' + p + ')'), expect='cases differ')
case('the certificates of modes Ka and Kb exchanged', only='conv1/Ka', cert=swap('conv1/Ka', 'conv1/Kb'), expect='conv1/Ka: header')
case('a stored minimum altered', cert=edit_min('conv1/none'), expect='stored minima')
case('reactions altered (conv1 without Kb)',
     lib=("'conv1': [('Ka', 'C', 'Cp'), ('Kb', 'C', 'Cp'), ('P', 'Cp', 'C')]", "'conv1': [('Ka', 'C', 'Cp'), ('P', 'Cp', 'C')]"),
     expect='header of the certificate')
case('kernel row of a complex altered (alpha and 1 - alpha exchanged)',
     lib=("rows[c] = enz(e) + al[c] * rows[s] + (1 - al[c]) * rows[q]", "rows[c] = enz(e) + al[c] * rows[q] + (1 - al[c]) * rows[s]"),
     expect='S K~ R~ = 0')
case('denominator D without the phosphatase term',
     lib=("return sum(fl[c]['beta'] for c in kin) + sum(fl[c]['phi'] for c in pho)", "return sum(fl[c]['beta'] for c in kin)"),
     expect='S K~ R~ = 0')
case('laws in another order (sign normalization)',
     lib=("        self.L = sp.Matrix(L)", "        self.L = sp.Matrix(L[::-1])"), expect='L[:, free] = I')
case('a hexagon vertex missing', lib=("return [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]",
                                      "return [(1, 0), (0, 1), (-1, 0), (0, -1), (1, -1)]"), expect='vertex count')
case('an extra polytope vertex', lib=("return [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]",
                                      "return [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (1, 1)]"))
case('wrong loading substitution (one complex left out)',
     lib=("sub = {M.x[e]: u[e] + W * sum(M.x[c] for c in M.cpl if c.split(':')[0] == e) for e in M.free_enz}",
          "sub = {M.x[e]: u[e] + W * sum(M.x[c] for c in M.cpl[1:] if c.split(':')[0] == e) for e in M.free_enz}"),
     expect='conv1/none: coefficients')
case('a clamped mode computed as standalone', only='conv1/Ka',
     lib=("self.free_enz = [e for e in self.enzymes if e not in self.clamped]", "self.free_enz = list(self.enzymes)"),
     expect='header of the certificate')


def run(name, only, lib, cert, expect):
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'certificates'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_modules.py'), os.path.join(T, 'verifiers'))
        for f in ('modkernel.py', 'exact.py'):
            shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        c = json.load(open(os.path.join(R_, 'certificates', 'modules.json')))
        if cert:
            cert(c)
        json.dump(c, open(os.path.join(T, 'certificates', 'modules.json'), 'w'))
        if lib:
            p = os.path.join(T, 'lib', 'modkernel.py'); s = open(p).read()
            assert lib[0] in s, f'test setup: {lib[0][:60]} not found'
            open(p, 'w').write(s.replace(lib[0], lib[1]))
        p = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_modules.py'), '--only', only],
                           capture_output=True, text=True, timeout=600)
        out = p.stdout + p.stderr
        ok = p.returncode != 0 and 'VerificationError' in out and expect in out and 'VERIFIED' not in p.stdout
        return ok, out.strip().splitlines()[-1] if out.strip() else ''
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    for name, only, lib, cert, expect in cases:
        ok, last = run(name, only, lib, cert, expect)
        bad += not ok
        print(('PASS' if ok else 'FAIL'), name, '|', last[-150:], flush=True)
    # control: the undamaged copy passes, and a partial run never prints a verdict
    ok, last = run('control', 'conv1/none,conv1/Ka', None, None, '')
    ctrl = (not ok) and 'PARTIAL CHECK PASSED' in last
    print(('PASS' if ctrl else 'FAIL'), 'control: undamaged copy accepted, partial run gives no verdict |', last[-120:])
    bad += not ctrl
    print(f'{len(cases) + 1 - bad} of {len(cases) + 1} module tests passed')
    sys.exit(1 if bad else 0)
