"""Tests of the runner review/verify.py --certificates (execution management only; no mathematical verification is
replaced: the verifiers of the proofs are run by verify.py itself and by their own negative tests).

The runner must fail when a verifier is missing or extra, an input has changed, a verifier reads code/, the list is empty,
python -O is used, a verifier exits with an error, its last line is not the success marker, or it writes outside review/out;
in incremental mode it must reuse an unchanged result and rerun a verifier whose input changed.

v2.17: the copies keep only a fixed allowlist of fast verifiers (v2.16 kept everything not on a list of slow ones, so the new
33-minute verify_nonexit.py ran seven times and the test did not finish in 900 s) plus a mock verifier; every runner call
has a timeout, reported as a failure.
Usage: python3 tests/test_runner.py   (from review/; copies the archive to a temporary folder)"""
import hashlib, json, os, shutil, subprocess, sys, tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
KEEP = ('verify_mapk.py', 'verify_levels.py', 'verify_generator_cones.py', 'verify_word_grammar.py', 'verify_prefix_end.py',
        'verify_charts.py')
TIMEOUT = 600
MOCK = '''import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, '..', 'certificates', 'zmock.json')))
os.makedirs(os.path.join(HERE, '..', 'out'), exist_ok=True)
json.dump([dict(id='MOCK', status='ANALYTIC_PROOF', what='mock')], open(os.path.join(HERE, '..', 'out', 'ledger_zmock.json'), 'w'))
print(d['line'])
sys.exit(d['code'])
'''


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def fresh():
    tmp = tempfile.mkdtemp()
    for d in ('review', 'data'):
        shutil.copytree(os.path.join(REPO, d), os.path.join(tmp, d), ignore=shutil.ignore_patterns('out', '__pycache__', '.vcache'))
    os.makedirs(os.path.join(tmp, 'code'))
    open(os.path.join(tmp, 'code', 'secret.py'), 'w').write('x = 1\n')
    for f in ('reproduce.py', 'checks.tsv'):
        shutil.copy(os.path.join(REPO, f), tmp)
    light(tmp)
    return tmp


def manifest(tmp):
    p = os.path.join(tmp, 'review', 'VERIFIERS.json')
    return p, json.load(open(p))


def light(tmp):
    """keep the fast allowlist and add the mock verifier (line VERIFIED, exit 0)"""
    p, m = manifest(tmp)
    m['verifiers'] = [v for v in m['verifiers'] if v['script'] in KEEP]
    vd = os.path.join(tmp, 'review', 'verifiers')
    for f in os.listdir(vd):
        if f not in KEEP:
            os.remove(os.path.join(vd, f))
    open(os.path.join(vd, 'verify_zmock.py'), 'w').write(MOCK)
    set_mock(tmp, 'VERIFIED mock', 0, m)
    json.dump(m, open(p, 'w'))


def set_mock(tmp, line, code, m=None, record=True):
    cert = os.path.join(tmp, 'review', 'certificates', 'zmock.json')
    json.dump(dict(line=line, code=code), open(cert, 'w'))
    if not record:
        return
    save = m is None
    if save:
        p, m = manifest(tmp)
    m['verifiers'] = [v for v in m['verifiers'] if v['script'] != 'verify_zmock.py']
    m['verifiers'].append(dict(script='verify_zmock.py', kind='proof', results='mock', inputs=['certificates/zmock.json'],
                               success='VERIFIED', cost='fast',
                               sha256={'verifiers/verify_zmock.py': sha(os.path.join(tmp, 'review', 'verifiers', 'verify_zmock.py')),
                                       'certificates/zmock.json': sha(cert)}))
    if save:
        json.dump(m, open(p, 'w'))


def runner(tmp, *extra, opt=False):
    cmd = [sys.executable] + (['-O'] if opt else []) + [os.path.join(tmp, 'review', 'verify.py'), '--certificates'] + list(extra)
    tdir = os.path.join(tmp, '_tmp')                # the runner allows writes in its temp dir: keep that apart from the copy
    os.makedirs(tdir, exist_ok=True)
    env = dict(os.environ, TMPDIR=tdir)
    try:
        return subprocess.run(cmd, cwd=tmp, capture_output=True, text=True, timeout=TIMEOUT, env=env)
    except subprocess.TimeoutExpired:
        return None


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
    runner(tmp, '--record-hashes')          # hashes now match: only the audit of file reads can catch it
def t_empty(tmp):
    p, m = manifest(tmp); m['verifiers'] = []; json.dump(m, open(p, 'w'))
    for f in os.listdir(os.path.join(tmp, 'review', 'verifiers')):
        os.remove(os.path.join(tmp, 'review', 'verifiers', f))
def t_exit_code(tmp):
    set_mock(tmp, 'VERIFIED mock', 3)
def t_last_line(tmp):
    set_mock(tmp, 'PARTIAL mock', 0)
def t_writes_outside(tmp):
    p = os.path.join(tmp, 'review', 'verifiers', 'verify_zmock.py')
    s = open(p).read().replace("print(d['line'])", "open(os.path.join(HERE, '..', 'stray.txt'), 'w').write('x')\nprint(d['line'])")
    open(p, 'w').write(s)
    set_mock(tmp, 'VERIFIED mock', 0)


bad = 0
def report(name, ok):
    global bad
    print(f'{name:44s} {"PASS" if ok else "FAIL"}', flush=True)
    bad += not ok


tmp = fresh(); r = runner(tmp)
report('unchanged archive passes', r is not None and r.returncode == 0)
# incremental: reuse when unchanged, rerun when an input changed (hashes recorded as a legitimate update would)
r1 = runner(tmp, '--mode', 'incremental')
reused = r1 is not None and r1.returncode == 0 and all('reused' in l for l in r1.stdout.splitlines() if l.startswith('verify_'))
report('incremental reuses unchanged results', reused)
set_mock(tmp, 'VERIFIED mock (changed input)', 0)
r2 = runner(tmp, '--mode', 'incremental')
line = [l for l in (r2.stdout.splitlines() if r2 else []) if l.startswith('verify_zmock.py')]
report('incremental reruns a changed verifier', r2 is not None and r2.returncode == 0 and line and 'reused' not in line[0]
       and 'changed input' in line[0]
       and all('reused' in l for l in r2.stdout.splitlines() if l.startswith('verify_') and not l.startswith('verify_zmock')))
shutil.rmtree(tmp)
for name, fn, opt in (('a verifier missing', t_missing, False), ('an unlisted verifier', t_extra, False),
                      ('a certificate changed', t_changed, False), ('a verifier reads code/', t_reads_code, False),
                      ('no verifier listed', t_empty, False), ('python -O', lambda t: None, True),
                      ('a verifier exits with an error', t_exit_code, False),
                      ('last line is not the success marker', t_last_line, False),
                      ('a verifier writes outside review/out', t_writes_outside, False)):
    tmp = fresh(); fn(tmp); r = runner(tmp, opt=opt)
    report(name + ' is rejected', r is not None and r.returncode != 0)
    shutil.rmtree(tmp)
print(f'\n{bad} failures')
sys.exit(1 if bad else 0)
