"""Shared harness of the negative tests (v2.12). A case is (description, verifier args, damage, expected message). A damage
of a source file records the damaged line range; the verifier then runs under tests/dmgrun.py, and a case counts as
REJECTED only if the verifier fails deliberately (VerificationError with the expected message). A source damage whose lines
never run is reported as NOT EXERCISED: such a test cannot show anything about the code under test (v2.11 found one:
a damage in lib/c23.py while the top-tier tester lives in lib/c23t.py). Data damages (certificates, inputs) are bound to the
verifier through the files it reads and are not probed."""
import json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
R_ = os.path.dirname(HERE)


def lib(fname, a, b, where='lib'):
    def f(T):
        p = os.path.join(T, where, fname); s = open(p).read()
        assert a in s, f'test setup: {a[:70]}'
        i = s.index(a)
        s2 = s[:i] + b + s[i + len(a):]
        lo = s2[:i].count('\n') + 1
        hi = lo + max(b.count('\n'), 0)
        open(p, 'w').write(s2)
        return (p, lo, hi)
    return f


def ver(script, a, b):
    return lib(script, a, b, where='verifiers')


def data(fname, fn):
    def f(T):
        p = os.path.join(T, fname); d = json.load(open(p)); fn(d); json.dump(d, open(p, 'w'))
        return None
    return f


def run(script, case, data_files, timeout=3600):
    desc, args, damage, msg = case
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'research', 'certificates', 'out'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', script), os.path.join(T, 'verifiers'))
        for f in os.listdir(os.path.join(R_, 'lib')):
            if f.endswith('.py'):
                shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        for f in data_files:
            shutil.copy(os.path.join(R_, f), os.path.join(T, f))
        probe = damage(T)
        cmd = [sys.executable, '-I', '-B']
        hit = os.path.join(T, 'DAMAGE_HIT')
        if probe:
            cmd += [os.path.join(HERE, 'dmgrun.py'), hit, probe[0], str(probe[1]), str(probe[2])]
        cmd += [os.path.join(T, 'verifiers', script)] + args
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = r.stdout + r.stderr
        rejected = r.returncode != 0 and 'VerificationError' in out and msg in out
        exercised = (not probe) or os.path.exists(hit)
        status = 'REJECTED' if rejected and exercised else ('NOT EXERCISED' if not exercised else 'NOT REJECTED')
        return status, out
    finally:
        shutil.rmtree(T)


def main(script, CASES, data_files, argv):
    if argv:
        CASES = [c for c in CASES if any(a in c[0] for a in argv)]
    bad = 0
    for c in CASES:
        st, out = run(script, c, data_files)
        bad += st != 'REJECTED'
        print(f'{"REJECTED (ok)" if st == "REJECTED" else st}  {c[0]}', flush=True)
        if st != 'REJECTED':
            print(out[-600:])
    print(f'\n{len(CASES) - bad} of {len(CASES)} damaged inputs rejected (every source damage exercised)')
    return 1 if bad else 0
