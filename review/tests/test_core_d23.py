"""Negative tests of verify_core_d23.py (P143 / Proposition S121, v2.9).

    python3 review/tests/test_core_d23.py

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message). Region tests run on the first 96 rows.
"""
import json, os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/core_d23.json']


def lib(fname, a, b):
    def f(T):
        p = os.path.join(T, 'lib', fname); s = open(p).read()
        assert a in s, f'test setup: {a[:70]}'
        open(p, 'w').write(s.replace(a, b, 1))
    return f


def data(fname, fn):
    def f(T):
        p = os.path.join(T, fname); d = json.load(open(p)); fn(d); json.dump(d, open(p, 'w'))
    return f


def setdom(key, val):
    def fn(d):
        d['domains']['gen'][key] = val
    return fn


SETUP, GEN = ['--only', 'SETUP'], ['--only', 'gen', '--rows', '0:96']
CASES = [
    ('mirror without the exchange V1 <-> V2 (improper symmetric reduction)', SETUP,
     lib('core_d.py', 'sw = (g[0], g[1], g[2], g[3], g[4], g[6], g[5], g[7], g[8])', 'sw = (g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8])'),
     'mirror images'),
    ('a letter of the four replaced (C1:10/01 for C1:10/00)', SETUP,
     lib('core_d.py', "FOUR = ('X:10/01', 'X:10/00', 'C1:10/00', 'FC:10/01')", "FOUR = ('X:10/01', 'X:10/00', 'C1:10/01', 'FC:10/01')"), 'the four letters'),
    ('similarity map with the wrong sign of V1', SETUP,
     lib('core_d.py', 'return [x[0] + x[2] * v2, x[1] - x[2] * v1, g * x[2]]', 'return [x[0] + x[2] * v2, x[1] + x[2] * v1, g * x[2]]'), 'VerificationError'),
    ('exit vector of FC without the W term', SETUP,
     lib('core_d.py', "e[0:3] = [r0 * (z1 + bb + W), r0 * (z2 - aa), r0 * gg]", "e[0:3] = [r0 * (z1 + bb), r0 * (z2 - aa), r0 * gg]"),
     'Lemma S99 (d)'),
    ('one similarity order dropped (not closed under V1 <-> V2)', SETUP,
     lib('core_d.py', 'sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, -sg * q_, sg * p_)]', 'sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, sg * p_, -sg * q_)]'),
     'closed under'),
    ('region: the similarity segment reversed (phi < plo)', SETUP,
     lib('core_d.py', 'phi = P2 - 1 - n3 * (1 + M_)', 'phi = n2 * (n3 + 1) * (1 + M_) - 1'), 'region fact'),
    ('box corners incomplete (zeta_1 = +theta only)', SETUP,
     lib('core_d.py', 'for s1, s2 in itertools.product((1, -1), repeat=2):', 'for s1, s2 in itertools.product((1,), (1, -1)):'), 'counts'),
    ('certificate for other rows (digest)', GEN, data('certificates/core_d23.json', lambda d: d.update(row_digest='0' * 64)), 'certificate rows'),
    ('a failing case listed', GEN, data('certificates/core_d23.json', setdom('failures', ['0:0:1:1'])), 'complete, no failure'),
    ('cases missing (count)', GEN, data('certificates/core_d23.json', setdom('cases', 108287)), 'complete, no failure'),
    ('an invalid lower bound index', GEN, data('certificates/core_d23.json', setdom('nonzero_lower_bounds', {'0:0:1:1': 7})), 'case 0:0:1:1'),
    ('region changed: the lower bound of W dropped (W + 1 = 2 + w)', GEN,
     lib('core_d.py', "Wd = {'gen': 4 * (cv + 1) * P * av,", "Wd = {'gen': 0 * (cv + 1) * P * av + 2,"), 'failing cases'),
    ('lead and coefficient roles exchanged in the test', GEN,
     lib('c23.py', 'parts = [self.split(r[1]), self.split(r[0]), self.split(r[2])]', 'parts = [self.split(r[0]), self.split(r[1]), self.split(r[2])]'),
     'failing cases'),
    ('lead coefficient negated', GEN, lib('core_d.py', 'coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))', 'coef = (-Wd * QQ, 2 * QQ, 3 * (Wd + 1))'),
     'failing cases'),
]


def run(case):
    desc, args, damage, msg = case
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'research', 'certificates', 'out'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_core_d23.py'), os.path.join(T, 'verifiers'))
        for f in os.listdir(os.path.join(R_, 'lib')):
            if f.endswith('.py'):
                shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        for f in DATA:
            shutil.copy(os.path.join(R_, f), os.path.join(T, f))
        damage(T)
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_core_d23.py')] + args,
                           capture_output=True, text=True, timeout=3600)
        out = r.stdout + r.stderr
        return r.returncode != 0 and 'VerificationError' in out and msg in out, out
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    for c in CASES:
        ok, out = run(c)
        bad += not ok
        print(f'{"REJECTED (ok)" if ok else "NOT REJECTED"}  {c[0]}', flush=True)
        if not ok:
            print(out[-600:])
    print(f'\n{len(CASES) - bad} of {len(CASES)} damaged inputs rejected')
    sys.exit(1 if bad else 0)
