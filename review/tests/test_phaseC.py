"""Negative tests of the Phase C verifier (review/verifiers/verify_phaseC.py), v2.7 (one case added in v2.8).

    python3 review/tests/test_phaseC.py
(Counting the merge sign on the other side for both law and row wedges changes nothing: the degrees are equal, so
the two changes cancel - a gauge, not an error; the test damages one side only.)
Each case copies the verifier and its library to a temporary folder, damages one definition and requires a deliberate
rejection (VerificationError with the expected message) in the section it affects.
"""
import os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ('rootpoly.py', 'domains.py', 'mapkcomp.py', 'transfer.py', 'compose.py', 'shared.py', 'modkernel.py', 'qsqrt.py', 'exact.py')
CASES = [
    ('a root missing from the claimed vertex set', 'POLY', 'rootpoly.py',
     "for i in range(m) for j in range(m) if i != j}", "for i in range(m) for j in range(m) if i < j or (i, j) == (1, 0)}", 'roots'),
    ('the origin dropped from a sign-restricted polytope', 'POLY', 'rootpoly.py',
     "out = {tuple(Fraction(0) for _ in range(m))} if any(signs) else set()", "out = set()", 'restricted'),
    ('G0-2: the v2.7 vertex statement (0 a vertex only when every route is signed)', 'POLY', 'rootpoly.py',
     "return sum(1 for z in signs if z == 0) <= 1", "return all(signs)", '0 is a vertex iff'),
    ('Bj1x with the parity of the subtracted term exchanged', 'DOM', 'domains.py',
     "+ Zj + c + 1 - c * (j % 2)) + s", "+ Zj + c + 1 - c * (1 - j % 2)) + s", 'Bj1x = beta'),
    ('BL1x with the parity class of T exchanged', 'DOM', 'domains.py',
     "+ Z + c + 1 - c * (1 - T % 2)), X", "+ Z + c + 1 - c * (T % 2)), X", 'BL1x = beta'),
    ('the suffix weights of Bj1x on the wrong class', 'DOM', 'domains.py',
     "s = (c + 1) * q + e1 if (j % 2 == 0) != (T % 2 == 1) else q + (c + 1) * e1",
     "s = q + (c + 1) * e1 if (j % 2 == 0) != (T % 2 == 1) else (c + 1) * q + e1", 'Bj1x = beta'),
    ('delta of the rule forms altered', 'DOM', 'domains.py',
     "delta = (2 * ns[i] * Pi + 1) * M - 1", "delta = (2 * ns[i] * Pi + 1) * M", 'beta - delta'),
    ('empty products evaluated as 0', 'DOM', 'domains.py',
     "    r = 1\n    for u in range(a, b + 1):", "    r = 1 if a <= b else 0\n    for u in range(a, b + 1):", 'VerificationError'),
    ('standalone and clamped pair modules exchanged in the composition', 'MAPK', 'mapkcomp.py',
     "Net({'KK': FAM['KK'], 'K': FAM['K']}, PAIR), Net({'KK': FAM['KK'], 'K': FAM['K']}, PAIR, ('KKKp',)))",
     "Net({'KK': FAM['KK'], 'K': FAM['K']}, PAIR, ('KKKp',)), Net({'KK': FAM['KK'], 'K': FAM['K']}, PAIR))", 'share only the input kinase'),
    ('the near-equilibrium route of the unsafe family moved', 'MAPK', 'mapkcomp.py',
     "(e, s, q) == ('P', 'KKp', 'KK')", "(e, s, q) == ('P', 'Kp', 'K')", 'leading coefficient'),
    ('contraction of the last instead of the first local element', 'XFER', 'transfer.py',
     "state = {(lk[1:], rk[1:]): c for (lk, rk), c in state.items() if lk and rk and lk[0] == u and rk[0] == p}",
     "state = {(lk[:-1], rk[1:]): c for (lk, rk), c in state.items() if lk and rk and u in lk and rk[0] == p}", 'VerificationError'),
    ('wedge sign of the law side dropped (the row side kept)', 'XFER', 'transfer.py',
     "new[key] = new.get(key, zero) + c * (sl * sr * cl) * cr * term", "new[key] = new.get(key, zero) + c * (sr * cl) * cr * term",
     'transfer = determinant'),
    ('row contraction skipped (unequal degrees)', 'XFER', 'transfer.py',
     "if lk and rk and lk[0] == u and rk[0] == p}", "if lk and lk[0] == u}", 'VerificationError'),
    ('a local row vector moved outside its tier (ring coordinate of the wrong tier)', 'XFER', 'transfer.py',
     "vecs = [Rk.row(idx[f'T{t}_{ns[t]}']) for t in range(L)]", "vecs = [Rk.row(idx[f'T{t}_{max(ns[t] - 1, 0)}']) for t in range(L)]",
     'VerificationError'),
]


def run(sec, lib, a, b):
    T = tempfile.mkdtemp()
    try:
        os.makedirs(os.path.join(T, 'verifiers')); os.makedirs(os.path.join(T, 'lib'))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_phaseC.py'), os.path.join(T, 'verifiers'))
        for f in LIBS:
            shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        if lib:
            p = os.path.join(T, 'lib', lib); s = open(p).read()
            assert a in s, f'test setup: {a[:60]}'
            open(p, 'w').write(s.replace(a, b))
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_phaseC.py'), '--only', sec],
                           capture_output=True, text=True, timeout=900)
        return r.returncode, r.stdout + r.stderr
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    for name, sec, lib, a, b, expect in CASES:
        rc, out = run(sec, lib, a, b)
        ok = rc != 0 and expect in out and 'VERIFIED' not in out
        bad += not ok
        print('PASS' if ok else 'FAIL', name, '|', (out.strip().splitlines() or [''])[-1][-130:], flush=True)
    rc, out = run('POLY,DOM', None, None, None)
    ok = rc == 0 and 'PARTIAL CHECK PASSED' in out and 'VERIFIED' not in out
    bad += not ok
    print('PASS' if ok else 'FAIL', 'control: undamaged copy accepted, partial run gives no verdict')
    print(f'{len(CASES) + 1 - bad} of {len(CASES) + 1} Phase C tests passed')
    sys.exit(1 if bad else 0)
