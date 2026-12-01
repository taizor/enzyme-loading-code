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


def certificates():
    vdir = os.path.join(HERE, 'review', 'verifiers')
    vs = sorted(f for f in os.listdir(vdir) if f.startswith('verify_') and f.endswith('.py'))
    bad = 0
    for v in vs:
        t0 = time.time()
        p = subprocess.run([sys.executable, os.path.join(vdir, v)], cwd=os.path.join(HERE, 'review'),
                           capture_output=True, text=True)
        last = (p.stdout.strip().splitlines() or ['(no output)'])[-1]
        ok = p.returncode == 0 and last.startswith('VERIFIED')
        bad += not ok
        print(f'{v:40s} {"PASS" if ok else "FAIL"} {time.time() - t0:6.1f} s  {last}', flush=True)
        if not ok:
            print(p.stdout[-2000:], p.stderr[-2000:])
    print(f'\n{len(vs) - bad} passed, {bad} failed')
    return bad == 0


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    for m in ('smoke', 'main', 'certificates', 'regenerate'):
        g.add_argument('--' + m, action='store_true')
    g.add_argument('--only', help='comma-separated row ids, run with only the build rows they need')
    ap.add_argument('--work', default='work_review')
    ap.add_argument('--reuse', action='store_true')
    ap.add_argument('--list', action='store_true')
    a = ap.parse_args()
    if a.certificates:
        sys.exit(0 if certificates() else 1)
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
