"""Negative tests of the composition verifier (review/verifiers/verify_composition.py).

    python3 review/tests/test_composition.py
Each case copies the verifier and its library to a temporary folder, damages the library and requires a rejection.
"""
import os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES = [
    ('kernel row of a complex altered in the network code',
     "rows[c] = enz(e) + self.al[c] * rows[s] + (1 - self.al[c]) * rows[q]",
     "rows[c] = enz(e) + self.al[c] * rows[q] + (1 - self.al[c]) * rows[s]", 'S K~ R~ = 0'),
    ('a family law without the complexes of its forms as enzymes',
     "row[self.idx[c]] += (s in fs) + (e in fs)", "row[self.idx[c]] += (s in fs)", 'VerificationError'),
    ('kappa without the sign (-1)^r',
     "target = ctx.from_dict({(0,) * len(ctx.names()): (-1) ** net.r})", "target = ctx.from_dict({(0,) * len(ctx.names()): 1})",
     'kappa'),
    ('a phosphatase term missing from N_step',
     "        Nst[st] = tot + t\n", "        Nst[st] = tot\n", 'VerificationError'),
]
bad = 0
for name, a, b, expect in CASES:
    T = tempfile.mkdtemp()
    try:
        os.makedirs(os.path.join(T, 'verifiers')); os.makedirs(os.path.join(T, 'lib'))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_composition.py'), os.path.join(T, 'verifiers'))
        for f in ('compose.py', 'modkernel.py', 'exact.py'):
            shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        p = os.path.join(T, 'lib', 'compose.py'); s = open(p).read()
        assert a in s, f'test setup: {a[:50]}'
        open(p, 'w').write(s.replace(a, b))
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_composition.py')],
                           capture_output=True, text=True, timeout=900)
        out = r.stdout + r.stderr
        ok = r.returncode != 0 and expect in out and 'VERIFIED' not in r.stdout
    finally:
        shutil.rmtree(T)
    bad += not ok
    print('PASS' if ok else 'FAIL', name, '|', (out.strip().splitlines() or [''])[-1][-140:], flush=True)
print(f'{len(CASES) - bad} of {len(CASES)} composition tests passed')
sys.exit(1 if bad else 0)
