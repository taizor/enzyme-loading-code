"""Negative tests of the ledger (review/ledger.py): no partial, failed or stale record may count as evidence.

    python3 review/tests/test_ledger.py
Each case builds a damaged record in a temporary folder (the archive is not modified) and requires rejection.
"""
import json, os, shutil, sys, tempfile

HERE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(HERE, 'review'))
sys.path.insert(0, HERE)
import ledger as L
import reproduce as RP

ROWS = {r['id']: r for r in RP.load()}
T = tempfile.mkdtemp()
cases = []


def case(name):
    def deco(f):
        cases.append((name, f)); return f
    return deco


def log(name, text, sub='release_check_t'):
    d = os.path.join(T, 'reference_logs', sub)
    os.makedirs(d, exist_ok=True)
    p = os.path.join(d, name)
    open(p, 'w').write(text)
    return p


def parts_with(lines):
    src = open(os.path.join(HERE, 'review', 'RUN_PARTS.tsv')).read().split('\n')
    keep = [l for l in src if l and (l.startswith('#') or l.startswith('row\t') or not any(l.startswith(r + '\t') for r, _ in lines))]
    p = os.path.join(T, 'parts.tsv')
    open(p, 'w').write('\n'.join(keep + ['\t'.join(c) for _, c in lines]) + '\n')
    return p


def status_of(row, parts, rdir=None):
    obl, ev = (L.build(parts) if rdir is None else L.build(parts, rdir))[:2]
    return [o for o in obl if o[0] == row][0][5], [e for e in ev if e[0] == row]


@case('the archived partial log P143.log (two start lines) is rejected')
def _():
    r = ROWS['P143']
    ok, *_, why = L.check_log(os.path.join(HERE, 'reference_logs', 'release_check', 'P143.log'), r['command'], r['expect'], 'P143')
    assert not ok and 'pattern' in why, why


@case('P143 supported only by P143.log is not credited')
def _():
    r = ROWS['P143']
    p = parts_with([('P143', ['P143', 'all', 'reference_logs/release_check/P143.log', r['command'], '-', '-', r['expect'], '', ''])])
    empty = os.path.join(T, 'no_verifier_run'); os.makedirs(empty, exist_ok=True)   # logs only (v2.9: P143 also has a verifier)
    st, ev = status_of('P143', p, empty)
    assert st == 'NO_ACCEPTED_LOG' and any(e[2] == 'REJECTED' for e in ev), (st, ev)


@case('a log with the start line only is rejected')
def _():
    r = ROWS['L117']
    ok, *_, why = L.check_log(log('L117.log', f'$ {r["command"]}\n'), r['command'], r['expect'], 'L117')
    assert not ok and 'start line only' in why, why


@case('a log with the right output but a failing exit status is rejected')
def _():
    r = ROWS['L117']
    ok, *_, why = L.check_log(log('L117.log', f'$ {r["command"]}\nfailures: none\n#@ end exit=1 verdict=FAIL seconds=3 stamp=x\n'),
                              r['command'], r['expect'], 'L117')
    assert not ok and 'failure' in why, why


@case('a timed-out run is rejected')
def _():
    r = ROWS['L117']
    ok, *_, why = L.check_log(log('L117.log', f'$ {r["command"]}\nfailures: none\n#@ end exit=timeout verdict=FAIL seconds=9 stamp=x\n'),
                              r['command'], r['expect'], 'L117')
    assert not ok, why


@case('a log of another command is rejected')
def _():
    r = ROWS['L117']
    ok, *_, why = L.check_log(log('L117.log', '$ python3 something_else.py\nfailures: none\n'), r['command'], r['expect'], 'L117')
    assert not ok and 'another command' in why, why


@case('a log whose report gives FAIL is rejected')
def _():
    r = ROWS['L117']
    p = log('L117.log', f'$ {r["command"]}\nfailures: none\n', 'release_check_r')
    open(os.path.join(os.path.dirname(p), 'report.md'), 'w').write('| id | results | verdict | minutes |\n|---|---|---|---|\n| L117 | x | FAIL | 0.1 |\n')
    ok, *_, why = L.check_log(p, r['command'], r['expect'], 'L117')
    assert not ok and 'FAIL' in why, why


@case('a complete log with the end line counts as RERUN_VERIFIED (control)')
def _():
    r = ROWS['L117']
    ok, k, cs, es, why = L.check_log(log('L117.log', f'$ {r["command"]}\nfailures: none\n#@ end exit=0 verdict=PASS seconds=3 stamp=x\n'),
                                     r['command'], r['expect'], 'L117')
    assert ok and L.level(k, cs, es) == 'RERUN_VERIFIED', (ok, cs, es, why)


@case('a chunked class with one chunk missing is rejected')
def _():
    src = [l.split('\t') for l in open(os.path.join(HERE, 'review', 'RUN_PARTS.tsv')) if l.startswith('P144\t')]
    keep = [c for c in src if c[1] != 'even/even chunk 5/8']
    p = parts_with([('P144', [x.rstrip('\n') for x in c]) for c in keep])
    empty = os.path.join(T, 'no_verifier_run'); os.makedirs(empty, exist_ok=True)   # logs only (v2.10: P144 also has a verifier)
    st, ev = status_of('P144', p, empty)
    assert st == 'NO_ACCEPTED_LOG' and any('add up' in e[4] for e in ev), (st, ev[-3:])


@case('a chunk listed twice (duplicate evidence) is rejected')
def _():
    src = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'review', 'RUN_PARTS.tsv')) if l.startswith('P145\t')]
    dup = [c for c in src if c[1] == 'odd/odd chunk 2/8']
    p = parts_with([('P145', c) for c in src + dup])
    empty = os.path.join(T, 'no_verifier_run'); os.makedirs(empty, exist_ok=True)   # logs only (v2.11: P145 also has a verifier)
    st, ev = status_of('P145', p, empty)
    assert st == 'NO_ACCEPTED_LOG', st


@case('a part with a failing class log (the earlier even/even run of P144) is rejected')
def _():
    src = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'review', 'RUN_PARTS.tsv')) if l.startswith('P144\t')]
    bad = ['P144', 'even/even', 'reference_logs/original_runs/core/d1bfin_eveneven_0_1.log', '-', '-', '-',
           r'^== even even chunk 0/1$ && ^5580 U parts, 11160 cases; failing U parts 0, failing cases 0\s*\Z', '', '']
    p = parts_with([('P144', c) for c in src if not c[1].startswith('even/even')] + [('P144', bad)])
    empty = os.path.join(T, 'no_verifier_run'); os.makedirs(empty, exist_ok=True)   # logs only (v2.10: P144 also has a verifier)
    st, _ = status_of('P144', p, empty)
    assert st == 'NO_ACCEPTED_LOG', st


@case('the same part listed twice in place of another is rejected')
def _():
    src = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'review', 'RUN_PARTS.tsv')) if l.startswith('P133\t')]
    p = parts_with([('P133', c) for c in [src[0], src[1], src[1]]])
    st, ev = status_of('P133', p)
    assert st == 'NO_ACCEPTED_LOG' and 'twice' in ev[-1][4], (st, ev[-1])


@case('the driver writes the end line; a failing command is recorded and rejected')
def _():
    w = os.path.join(T, 'work')
    os.makedirs(os.path.join(w, 'logs'))
    open(os.path.join(w, 'RELEASE_STAMP'), 'w').write('teststamp\n')
    good = {'id': 'L117', 'command': 'echo failures: none', 'expect': ROWS['L117']['expect']}
    ok, code, dt, path = RP.run(good, w, 60)
    r = L.check_log(path, good['command'], good['expect'], 'L117')
    assert ok and r[0] and L.level(*r[1:4]) == 'RERUN_VERIFIED', r
    badrow = {'id': 'L117', 'command': 'echo failures: none; false', 'expect': ROWS['L117']['expect']}
    ok, code, dt, path = RP.run(badrow, w, 60)
    r = L.check_log(path, badrow['command'], badrow['expect'], 'L117')
    assert not ok and not r[0] and 'exit=1' in open(path).read(), r


def fake_review():
    d = os.path.join(T, 'review')
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(os.path.join(d, 'out'))
    shutil.copy(os.path.join(HERE, 'review', 'VERIFIERS.json'), d)
    man = json.load(open(os.path.join(d, 'VERIFIERS.json')))
    led = os.path.join(d, 'out', 'ledger_x.json')
    json.dump([{'id': 'T18-F1', 'status': 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'what': 'w'}], open(led, 'w'))
    run = {'started': 't', 'complete': True, 'verifiers': [
        {'script': v['script'], 'sha256': v['sha256']['verifiers/' + v['script']], 'verdict': 'PASS',
         'outputs': {'out/ledger_x.json': L.sha(led)} if i == 0 else {}} for i, v in enumerate(man['verifiers'])]}
    json.dump(run, open(os.path.join(d, 'out', 'RUN.json'), 'w'))
    return d, run


@case('a finite regression registered alone does not make P144_dom independent (the analytic lemma is required)')
def _():
    d, run = fake_review()
    led = os.path.join(d, 'out', 'ledger_x.json')
    json.dump([{'id': 'DOM-STEPS', 'status': 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'what': '600 sizes'}], open(led, 'w'))
    run['verifiers'][0]['outputs'] = {'out/ledger_x.json': L.sha(led)}
    json.dump(run, open(os.path.join(d, 'out', 'RUN.json'), 'w'))
    obl, ev, _ = L.build(os.path.join(HERE, 'review', 'RUN_PARTS.tsv'), d)
    st = [o for o in obl if o[0] == 'P144_dom'][0][5]
    assert st != 'INDEPENDENT_VERIFIED', st


@case('v2.8: L77 is not independent without the cone certificates, nor L78 without the letter database')
def _():
    d, run = fake_review()
    led = os.path.join(d, 'out', 'ledger_x.json')
    ids = ['XFER-THEOREM', 'XFER-REGR', 'C3A-HULL', 'C3A-CHECK', 'C3B-GAUGE', 'C3B-CHECK', 'C3C-MONOMIALS', 'C6-LEVELS']
    json.dump([{'id': i, 'status': 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'what': 'w'} for i in ids], open(led, 'w'))
    run['verifiers'][0]['outputs'] = {'out/ledger_x.json': L.sha(led)}
    json.dump(run, open(os.path.join(d, 'out', 'RUN.json'), 'w'))
    obl, ev, _ = L.build(os.path.join(HERE, 'review', 'RUN_PARTS.tsv'), d)
    st = {o[0]: o[5] for o in obl}
    assert st['L77'] != 'INDEPENDENT_VERIFIED' and st['L78'] != 'INDEPENDENT_VERIFIED', st


@case('verifier results are read when RUN.json lists them (control)')
def _():
    d, _ = fake_review()
    res, note = L.run_evidence(d)
    assert 'T18-F1' in res, note


@case('a stale verifier result not listed in RUN.json is ignored')
def _():
    d, _ = fake_review()
    json.dump([{'id': 'T18-H2', 'status': 'INDEPENDENT_CERTIFICATE_VERIFIED', 'what': 'stale'}],
              open(os.path.join(d, 'out', 'ledger_old.json'), 'w'))
    res, note = L.run_evidence(d)
    assert 'T18-H2' not in res, res


@case('a verifier result changed after the run is refused')
def _():
    d, _ = fake_review()
    open(os.path.join(d, 'out', 'ledger_x.json'), 'a').write(' ')
    res, note = L.run_evidence(d)
    assert not res and 'changed' in note, note


@case('an incomplete verifier run counts for nothing')
def _():
    d, run = fake_review()
    run['complete'] = False
    json.dump(run, open(os.path.join(d, 'out', 'RUN.json'), 'w'))
    res, note = L.run_evidence(d)
    assert not res, note


@case('a run of other verifier versions counts for nothing')
def _():
    d, run = fake_review()
    run['verifiers'][0]['sha256'] = '0' * 64
    json.dump(run, open(os.path.join(d, 'out', 'RUN.json'), 'w'))
    res, note = L.run_evidence(d)
    assert not res and 'versions' in note, note


@case('no RUN.json: no independent evidence')
def _():
    d, _ = fake_review()
    os.remove(os.path.join(d, 'out', 'RUN.json'))
    res, note = L.run_evidence(d)
    assert not res, note


if __name__ == '__main__':
    bad = 0
    for name, f in cases:
        try:
            f(); print('PASS', name)
        except AssertionError as e:
            bad += 1; print('FAIL', name, '|', str(e)[:300])
    shutil.rmtree(T)
    print(f'{len(cases) - bad} of {len(cases)} ledger tests passed')
    sys.exit(1 if bad else 0)
