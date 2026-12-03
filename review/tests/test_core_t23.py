"""Negative tests of verify_core_t23.py (P145_c2 / Proposition S123 (C2), (C3), v2.11).

    python3 review/tests/test_core_t23.py

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message). Region tests run on the first 96 rows.
"""
import json, os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']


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
    ('a g = 0 letter included (thirteen letters)', SETUP,
     lib('core_t.py', "out = sorted(x for x, v in sing.items() if x[:2] != 'C0' and sp.expand(v[0]) != 0)",
         "out = sorted(x for x, v in sing.items() if x[:2] != 'C0' and x != 'X:00/01')"), 'twelve letters'),
    ('exit vector of C1 without the W term', SETUP,
     lib('core_t.py', "e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa + W), -r0 * gg]", "e[3:6] = [r0 * (-z1 - bb), r0 * (-z2 + aa), -r0 * gg]"),
     'Lemma S99 (d)'),
    ('letter block with n instead of m (the letter sits on tier L - 1)', SETUP,
     lib('core_t.py', "gg, aa, bb = (sp.sympify(x).subs(n, m) for x in sing[nm][:3])", "gg, aa, bb = (sp.sympify(x).subs(n, a) for x in sing[nm][:3])"),
     'Lemma S99 (d)'),
    ('box corners incomplete (zeta_1 = +theta only)', SETUP,
     lib('core_t.py', "                for s1, s2 in itertools.product((1, -1), repeat=2):\n                    z1, z2 = s1 * T1",
         "                for s1, s2 in itertools.product((1,), (1, -1)):\n                    z1, z2 = s1 * T1"), 'counts'),
    ('one similarity order dropped (not closed under V1 <-> V2)', SETUP,
     lib('core_d.py', 'sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, -sg * q_, sg * p_)]', 'sims += [(sg * P2, sg * p_, -sg * q_), (sg * P2, sg * p_, -sg * q_)]'),
     'closed under'),
    ('region: the similarity segment reversed (phi < plo)', SETUP,
     lib('core_d.py', 'phi = P2 - 1 - n3 * (1 + M_)', 'phi = n2 * (n3 + 1) * (1 + M_) - 1'), 'region fact'),
    ('denominator of theta_{L-1} with the wrong sign', SETUP,
     lib('core_t.py', 'hn=cv + 1, hd=Wd - cv + 1, exact=True,\n                lowfacts=dict(hd_minus_1=Wd - cv,',
         'hn=cv + 1, hd=cv + 1 - Wd, exact=True,\n                lowfacts=dict(hd_minus_1=cv - Wd,'), 'region fact'),
    ('region changed: the lower bound of W dropped (W + 1 = 2 + w)', GEN,
     lib('core_d.py', "Wd = {'gen': 4 * (cv + 1) * P * av,", "Wd = {'gen': 0 * (cv + 1) * P * av + 2,"), 'failing cases'),
    ('lead coefficient without the factor W (Wd QQ -> QQ)', GEN,
     lib('core_d.py', 'coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))', 'coef = (QQ, 2 * QQ, 3 * (Wd + 1))'), 'failing cases'),
    ('lead coefficient negated', GEN, lib('core_d.py', 'coef = (Wd * QQ, 2 * QQ, 3 * (Wd + 1))', 'coef = (-Wd * QQ, 2 * QQ, 3 * (Wd + 1))'),
     'failing cases'),
    ('exact test with the theta-free part negated (hn B - hd A)', GEN,
     lib('c23t.py', 'Ls.append(cf * (hd * T.get(0, Z) + hn * T.get(1, Z)))', 'Ls.append(cf * (hn * T.get(1, Z) - hd * T.get(0, Z)))'),
     'failing cases'),
]


def run(case):
    desc, args, damage, msg = case
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'research', 'certificates', 'out'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_core_t23.py'), os.path.join(T, 'verifiers'))
        for f in os.listdir(os.path.join(R_, 'lib')):
            if f.endswith('.py'):
                shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        for f in DATA:
            shutil.copy(os.path.join(R_, f), os.path.join(T, f))
        damage(T)
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_core_t23.py')] + args,
                           capture_output=True, text=True, timeout=3600)
        out = r.stdout + r.stderr
        return r.returncode != 0 and 'VerificationError' in out and msg in out, out
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    if len(sys.argv) > 1:                       # run only the cases whose description contains one of the arguments
        CASES = [c for c in CASES if any(a in c[0] for a in sys.argv[1:])]
    for c in CASES:
        ok, out = run(c)
        bad += not ok
        print(f'{"REJECTED (ok)" if ok else "NOT REJECTED"}  {c[0]}', flush=True)
        if not ok:
            print(out[-600:])
    print(f'\n{len(CASES) - bad} of {len(CASES)} damaged inputs rejected')
    sys.exit(1 if bad else 0)
