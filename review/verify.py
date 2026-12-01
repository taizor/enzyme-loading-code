"""Short verification paths for referees.

  python3 review/verify.py --smoke          representative exact checks of the main text, a few minutes
  python3 review/verify.py --main           every exact check of the main text that runs in minutes
  python3 review/verify.py --certificates   the independent verifiers of review/verifiers/ on the stored
                                            certificates of review/certificates/ (no search, no generation)
  python3 review/verify.py --regenerate     everything: the same as  python3 reproduce.py --tier full

  python3 review/verify.py --only ID,ID    the given rows of checks.tsv, with only the build rows they need

Options: --work DIR (default work_review), --reuse (resume in DIR), --list (show the rows and stop).
The modes --smoke and --main run rows of checks.tsv through the driver of reproduce.py, with only the build rows
that these rows need (from review/PROOF_MAP.tsv, column builds).  Rows marked numerical in PROOF_MAP.tsv are
not part of any proof and are left out of --smoke and --main.
"""
import argparse, csv, io, os, subprocess, sys, time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
import reproduce as R

SMOKE = ['T4_unsafe', 'L6_split', 'L6_7', 'T5_num', 'T5_mod', 'P9_scope', 'T18_univ', 'T18_hull', 'T18_unsafe',
         'S5_cert', 'S5_thermo', 'C174_unsafe']


def proof_map():
    t = open(os.path.join(HERE, 'review', 'PROOF_MAP.tsv')).read()
    return {r['id']: r for r in csv.DictReader(io.StringIO(t), delimiter='\t')}


def main_rows(pm):
    """Exact checks of the main text (their descriptions cite no result S..) that run in minutes."""
    import re
    return [i for i, r in pm.items() if r['kind'] == 'proof' and r['tier'] in ('quick', 'standard')
            and not re.search(r'\bS\d', r['results'])]


def sha(path):
    import hashlib
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def certificates(update=False):
    """Run every verifier of VERIFIERS.json under an audit hook; check versions, inputs and the files actually read."""
    import json, tempfile
    if sys.flags.optimize:
        sys.exit('refusing to run under python -O')
    R_ = os.path.join(HERE, 'review')
    man = json.load(open(os.path.join(R_, 'VERIFIERS.json')))
    vdir = os.path.join(R_, 'verifiers')
    present = sorted(f for f in os.listdir(vdir) if f.endswith('.py'))
    listed = sorted(v['script'] for v in man['verifiers'])
    if present != listed:
        sys.exit(f'verifiers present {present} differ from VERIFIERS.json {listed}')
    if not listed:
        sys.exit('no verifier listed: nothing would be checked')
    bad = 0; ran = 0
    outd = os.path.join(R_, 'out')
    os.makedirs(outd, exist_ok=True)
    for name in sorted(os.listdir(outd)):   # no result of an earlier run may survive into this one
        if os.path.isfile(os.path.join(outd, name)):
            os.remove(os.path.join(outd, name))
    record = {'started': time.strftime('%Y-%m-%dT%H:%M:%S'), 'python': sys.version.split()[0], 'verifiers': []}
    for v in man['verifiers']:
        files = ['verifiers/' + v['script']] + v['inputs']
        for f in files:
            h = sha(os.path.join(R_, f))
            if update:
                v.setdefault('sha256', {})[f] = h
            elif v['sha256'].get(f) != h:
                print(f'{v["script"]}: {f} differs from the version recorded in VERIFIERS.json'); bad += 1
        log = tempfile.mktemp(suffix='.json')
        t0 = time.time()
        p = subprocess.run([sys.executable, '-I', '-B', os.path.join(R_, 'lib', 'audit_run.py'), log, os.path.join(vdir, v['script'])],
                           cwd=R_, capture_output=True, text=True)
        ran += 1
        acc = json.load(open(log)) if os.path.exists(log) else []
        opened = [f for f in acc if not f.startswith('w:')]
        written = [f[2:] for f in acc if f.startswith('w:')]
        outdir = os.path.realpath(os.path.join(R_, 'out')) + os.sep
        bad_write = [f for f in written if not f.startswith(outdir) and not f.startswith(os.path.realpath(tempfile.gettempdir()))]
        code_dir = os.path.realpath(os.path.join(HERE, 'code')) + os.sep
        read_code = [f for f in opened if f.startswith(code_dir)]
        allowed = {os.path.realpath(os.path.join(R_, f)) for f in files}
        undeclared = [f for f in opened if f.startswith(os.path.realpath(HERE) + os.sep) and f not in allowed
                      and not f.endswith('.pyc') and os.sep + 'review' + os.sep + 'lib' + os.sep not in f and '__pycache__' not in f]
        last = (p.stdout.strip().splitlines() or ['(no output)'])[-1]
        ok = p.returncode == 0 and last.startswith(v['success']) and not read_code and not undeclared and not bad_write
        bad += not ok
        outs = {os.path.relpath(f, R_): sha(f) for f in sorted(set(written)) if f.startswith(outdir) and os.path.exists(f)}
        record['verifiers'].append({'script': v['script'], 'sha256': sha(os.path.join(vdir, v['script'])), 'kind': v['kind'],
                                    'verdict': 'PASS' if ok else 'FAIL', 'last_line': last, 'outputs': outs})
        print(f'{v["script"]:32s} {"PASS" if ok else "FAIL"} {time.time() - t0:6.1f} s  [{v["kind"]}] {last}', flush=True)
        if read_code: print('   reads code/:', read_code[:5])
        if undeclared: print('   reads undeclared files:', undeclared[:5])
        if bad_write: print('   writes outside review/out:', bad_write[:5])
        if not ok and p.returncode: print(p.stdout[-1500:], p.stderr[-1500:])
    if update:
        json.dump(man, open(os.path.join(R_, 'VERIFIERS.json'), 'w'), indent=1)
        print('VERIFIERS.json: hashes recorded')
    record['complete'] = bad == 0 and ran == len(listed)
    json.dump(record, open(os.path.join(outd, 'RUN.json'), 'w'), indent=1)   # read by review/ledger.py
    print(f'\n{ran - bad} of {ran} verifiers passed ({len(listed)} expected)')
    return bad == 0 and ran == len(listed)


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    for m in ('smoke', 'main', 'certificates', 'regenerate'):
        g.add_argument('--' + m, action='store_true')
    g.add_argument('--only', help='comma-separated row ids, run with only the build rows they need')
    ap.add_argument('--work', default='work_review')
    ap.add_argument('--reuse', action='store_true')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--record-hashes', action='store_true', help='with --certificates: write the current hashes into VERIFIERS.json')
    a = ap.parse_args()
    if a.certificates:
        sys.exit(0 if certificates(a.record_hashes) else 1)
    if a.regenerate:
        sys.exit(subprocess.call([sys.executable, os.path.join(HERE, 'reproduce.py'), '--tier', 'full', '--work', a.work]
                                 + (['--reuse'] if a.reuse else [])))
    pm = proof_map()
    want = SMOKE if a.smoke else a.only.split(',') if a.only else main_rows(pm)
    rows = R.load()
    byid = {r['id']: r for r in rows}
    need = set(want)
    for i in want:
        need |= set(x for x in pm[i]['builds'].split(',') if x)
        todo = list(byid[i]['needs'])
        while todo:
            j = todo.pop()
            if j not in need:
                need.add(j); todo += byid[j]['needs']; need |= set(x for x in pm[j]['builds'].split(',') if x)
    sel = [r for r in rows if r['id'] in need]
    est = sum(float(r['minutes'] or 0) for r in sel)
    print(f'{len(sel)} rows ({len(want)} selected, the rest are build rows or rows they need); estimate {est:.0f} min')
    for r in sel:
        print(f'  {r["id"]:14s} {r["tier"]:9s} {r["minutes"]:>5s} min  {r["results"][:80]}')
    if a.list:
        return
    R.prepare(a.work, a.reuse)
    fails = 0
    for r in sel:
        lim = max(6 * 3600, 3 * 60 * float(r['minutes'] or 0))
        ok, code, dt, log = R.run(r, a.work, lim)
        fails += not ok
        print(f'[{time.strftime("%H:%M:%S")}] {r["id"]:14s} {"PASS" if ok else "FAIL"} {dt / 60:5.1f} min', flush=True)
    print(f'\n{len(sel) - fails} passed, {fails} failed; logs in {a.work}/logs')
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
