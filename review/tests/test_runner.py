"""Negative tests of review/verify.py --certificates: the runner must fail when a verifier is missing or extra,
an input has changed, a verifier reads code/, the list is empty, or python -O is used.
Usage: python3 tests/test_runner.py   (from review/; copies the archive to a temporary folder)"""
import json, os, shutil, subprocess, sys, tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def fresh():
    tmp = tempfile.mkdtemp()
    for d in ('review', 'data'):
        shutil.copytree(os.path.join(REPO, d), os.path.join(tmp, d), ignore=shutil.ignore_patterns('out', '__pycache__'))
    os.makedirs(os.path.join(tmp, 'code'))
    open(os.path.join(tmp, 'code', 'secret.py'), 'w').write('x = 1\n')
    for f in ('reproduce.py', 'checks.tsv'):
        shutil.copy(os.path.join(REPO, f), tmp)
    return tmp


def runner(tmp, *extra, opt=False):
    cmd = [sys.executable] + (['-O'] if opt else []) + [os.path.join(tmp, 'review', 'verify.py'), '--certificates'] + list(extra)
    return subprocess.run(cmd, cwd=tmp, capture_output=True, text=True)


def light(tmp):
    """Leave out the slow verifiers, so each test takes little time."""
    slow = ('regress_theorem18_small.py', 'verify_modules.py', 'verify_composition.py', 'verify_core_d23.py', 'verify_letter_algebra.py', 'verify_core_d1.py', 'verify_core_t23.py', 'verify_core_t1.py', 'verify_core_b23.py', 'verify_core_a1.py', 'verify_core_bt1.py', 'verify_core_bj1.py', 'verify_h1.py', 'verify_transport.py', 'verify_exit.py')
    p = os.path.join(tmp, 'review', 'VERIFIERS.json'); m = json.load(open(p))
    m['verifiers'] = [v for v in m['verifiers'] if v['script'] not in slow]
    json.dump(m, open(p, 'w'))
    for f in slow:
        os.remove(os.path.join(tmp, 'review', 'verifiers', f))


def t_missing(tmp):
    os.remove(os.path.join(tmp, 'review', 'verifiers', 'verify_mapk.py'))
def t_extra(tmp):
    open(os.path.join(tmp, 'review', 'verifiers', 'verify_extra.py'), 'w').write("print('VERIFIED')\n")
def t_changed(tmp):
    p = os.path.join(tmp, 'review', 'certificates', 'mapk_thermo_states.json'); open(p, 'a').write(' ')
def t_reads_code(tmp):
    p = os.path.join(tmp, 'review', 'verifiers', 'verify_mapk.py')
    s = open(p).read().replace("if __name__ == '__main__':", "open(os.path.join(HERE, '..', 'code', 'secret.py')).read()\nif __name__ == '__main__':")
    open(p, 'w').write(s)
    r = runner(tmp, '--record-hashes')          # hashes now match: only the audit of file reads can catch it
def t_empty(tmp):
    p = os.path.join(tmp, 'review', 'VERIFIERS.json'); m = json.load(open(p)); m['verifiers'] = []; json.dump(m, open(p, 'w'))
    for f in os.listdir(os.path.join(tmp, 'review', 'verifiers')):
        os.remove(os.path.join(tmp, 'review', 'verifiers', f))

bad = 0
tmp = fresh(); light(tmp); r = runner(tmp)
ok = r.returncode == 0
print(f'{"unchanged archive":40s} {"passes (PASS)" if ok else "FAILS (FAIL)"}'); bad += not ok
for name, fn, opt in (('a verifier missing', t_missing, False), ('an unlisted verifier', t_extra, False),
                      ('a certificate changed', t_changed, False), ('a verifier reads code/', t_reads_code, False),
                      ('no verifier listed', t_empty, False), ('python -O', lambda t: None, True)):
    tmp = fresh(); light(tmp); fn(tmp); r = runner(tmp, opt=opt)
    ok = r.returncode != 0
    print(f'{name:40s} {"rejected (PASS)" if ok else "ACCEPTED (FAIL)"}'); bad += not ok
    shutil.rmtree(tmp)
print(f'\n{bad} failures')
sys.exit(1 if bad else 0)
