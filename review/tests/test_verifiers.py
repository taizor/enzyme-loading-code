"""Negative tests: each verifier must reject damaged certificates.  Usage: python3 tests/test_verifiers.py (from review/)."""
import copy, json, os, shutil, subprocess, sys, tempfile
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def run_with(cert_name, mutate, verifier, args):
    """Copy review/ to a temporary folder, damage one certificate, run the verifier; return True if it failed."""
    tmp = tempfile.mkdtemp()
    try:
        shutil.copytree(os.path.join(HERE, 'verifiers'), os.path.join(tmp, 'review', 'verifiers'))
        shutil.copytree(os.path.join(HERE, 'lib'), os.path.join(tmp, 'review', 'lib'))
        shutil.copytree(os.path.join(HERE, 'certificates'), os.path.join(tmp, 'review', 'certificates'))
        shutil.copytree(os.path.join(HERE, '..', 'data'), os.path.join(tmp, 'data'))
        if cert_name.endswith('.csv'):                      # a table of data/: mutate(text) returns the new text
            p = os.path.join(tmp, 'data', cert_name)
            new = mutate(open(p).read())
            open(p, 'w').write(new)
        else:
            p = os.path.join(tmp, 'review', 'certificates', cert_name)
            c = json.load(open(p)); mutate(c); json.dump(c, open(p, 'w'))
        r = subprocess.run([sys.executable, os.path.join(tmp, 'review', 'verifiers', verifier)] + args,
                           cwd=os.path.join(tmp, 'review'), capture_output=True, text=True)
        # rejected by a deliberate check (VerificationError), not by an unrelated crash
        return r.returncode != 0 and 'VERIFIED' not in r.stdout and 'VerificationError' in r.stderr
    finally:
        shutil.rmtree(tmp)


def shift_centre(c):
    c['states'][0]['z0'][3] = str(Q(c['states'][0]['z0'][3]) * (1 + Q(1, 10**6)))
def wrong_inertia(c):
    c['states'][1]['negative_eigenvalues_of_H'] = 1
def bad_H(c):
    c['states'][2]['H'][0][0] = str(-Q(c['states'][2]['H'][0][0]))
def big_radius(c):
    c['radius'] = '1/1000'
def same_box(c):
    c['states'][2]['z0'] = c['states'][1]['z0']

TESTS = [('MAPK: centre moved by 1e-6 (relative)', 'mapk_thermo_states.json', shift_centre, 'verify_mapk.py', ['thermo']),
         ('MAPK: inertia claimed wrongly', 'mapk_thermo_states.json', wrong_inertia, 'verify_mapk.py', ['thermo']),
         ('MAPK: H damaged', 'mapk_thermo_states.json', bad_H, 'verify_mapk.py', ['thermo']),
         ('MAPK: radius 1e-3', 'mapk_thermo_states.json', big_radius, 'verify_mapk.py', ['thermo']),
         ('MAPK: two boxes equal', 'mapk_thermo_states.json', same_box, 'verify_mapk.py', ['thermo'])]
extra = os.path.join(HERE, 'tests', 'more_tests.py')
if os.path.exists(extra):
    exec(open(extra).read())

bad = 0
for name, cert, mut, ver, args in TESTS:
    ok = run_with(cert, mut, ver, args)
    bad += not ok
    print(f'{name:60s} {"rejected (PASS)" if ok else "ACCEPTED (FAIL)"}', flush=True)
print(f'\n{len(TESTS) - bad} of {len(TESTS)} damaged certificates rejected')
sys.exit(1 if bad else 0)
