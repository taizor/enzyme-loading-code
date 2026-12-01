"""Dependency map of the code archive: which files each check uses, and the role of every file.

Writes review/FILES.tsv (one line per file of code/ and data/) and review/PROOF_MAP.tsv (one line per row of
checks.tsv, with the closure of files it uses).  Usage: python3 review/proof_map.py

A file uses another when its code (comments and docstrings excluded) names it: an import of a module of code/,
or a file name ending in .py, .sh, .json, .csv or .pkl.  A row uses the files named in its command, the files they
use (recursively), and the files of the rows it needs.  This over-approximates (a name in a string that is never
opened counts) and is meant as a map for readers, not as a proof of minimality.
"""
import os, re, csv, io, collections

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CODE, DATA = os.path.join(HERE, 'code'), os.path.join(HERE, 'data')
files = sorted(os.path.relpath(os.path.join(r, f), CODE) for r, ds, fs in os.walk(CODE) for f in fs
               if '__pycache__' not in r and not f.endswith('.pyc')) + sorted('data/' + f for f in os.listdir(DATA))
names = set(f for f in files if not f.startswith('data/')) | set(f[5:] for f in files if f.startswith('data/'))
names |= set(os.path.basename(f) for f in files if f.startswith('diag_d/'))
BASE = {os.path.basename(f): f for f in files if f.startswith('diag_d/')}
mods = {f[:-3]: f for f in files if f.endswith('.py')}


def code_text(path):
    """Text of a script without comments and docstrings (crude but safe for this purpose)."""
    t = open(path, errors='replace').read()
    if path.endswith('.py'):
        t = re.sub(r'(?s)("""|\'\'\').*?\1', ' ', t)
        t = '\n'.join(l.split('#', 1)[0] if not re.match(r'\s*#', l) else '' for l in t.split('\n'))
    elif path.endswith('.sh'):
        t = '\n'.join('' if re.match(r'\s*#', l) else l for l in t.split('\n'))
    return t


uses = {}
for f in files:
    if f.startswith('data/') or not (f.endswith('.py') or f.endswith('.sh')):
        uses[f] = set(); continue
    t = code_text(os.path.join(CODE, f))
    if f.startswith('diag_d/'):
        t = t.replace('diag_d/', '')
    u = set(BASE.get(n, n) for n in re.findall(r'[\w.+-]+\.(?:py|sh|json|csv|pkl)\b', t) if n in names)
    u.discard(f)
    for m in re.findall(r'^\s*(?:from\s+(\w+)\s+import|import\s+([\w, ]+))', t, re.M):
        for mod in ([m[0]] if m[0] else [x.strip().split(' ')[0] for x in m[1].split(',')]):
            if mod in mods and mods[mod] != f:
                u.add(mods[mod])
    uses[f] = u
# data files are named without the folder in the code
uses = {f: set(('data/' + n) if ('data/' + n) in files else n for n in u) for f, u in uses.items()}

rows = list(csv.DictReader(io.StringIO(open(os.path.join(HERE, 'checks.tsv')).read()), delimiter='\t'))
byid = {r['id']: r for r in rows}


def closure(start):
    seen, todo = set(), list(start)
    while todo:
        f = todo.pop()
        if f in seen or f not in uses:
            continue
        seen.add(f); todo += uses[f]
    return seen


def row_files(r, done=None):
    done = done if done is not None else set()
    if r['id'] in done:
        return set()
    done.add(r['id'])
    direct = set(n for n in re.findall(r'[\w./+-]+\.(?:py|sh|json|csv|pkl)\b', r['command']) if n in names)
    direct = set(BASE.get(os.path.basename(n), n) for n in direct)
    direct = set(('data/' + n) if ('data/' + n) in files else n for n in direct)
    s = closure(direct)
    for nid in [x for x in re.split(r'[ ,]+', r['needs']) if x]:
        s |= row_files(byid[nid], done)
    return s


def kind(r):
    d = r['results'].lower()
    if r['tier'] == 'build':
        return 'build'
    if 'not a proof' in d or 'numerical' in d or 'floating point' in d or d.startswith('figure'):
        return 'numerical'
    if d.startswith('driver'):
        return 'test'
    return 'proof'


rowfiles = {r['id']: row_files(r) for r in rows}
# build rows a row needs: those whose pickle files its command or files name (the needs column is not complete)
PROD = {p: r['id'] for r in rows if r['tier'] == 'build' for p in re.findall(r'[\w.-]+\.pkl', r['command'])}
TXT = {f: open(os.path.join(CODE, f), errors='replace').read() for f in files if f.endswith(('.py', '.sh'))}
def builds(r):
    txt = r['command'] + ''.join(TXT.get(f, '') for f in rowfiles[r['id']])
    b = set(PROD[p] for p in PROD if p in txt) | set(x for x in re.split(r'[ ,]+', r['needs']) if x in PROD.values())
    b.discard(r['id'])
    return b
blds = {r['id']: builds(r) for r in rows}
for i in list(blds):                       # builds of builds
    todo = list(blds[i])
    while todo:
        j = todo.pop()
        for k in blds.get(j, ()):
            if k not in blds[i]:
                blds[i].add(k); todo.append(k)
sections = open(os.path.join(HERE, 'SECTIONS.md')).read() + open(os.path.join(HERE, 'CHECKS.md')).read()
named = set(n for n in re.findall(r'`([\w.+-]+\.(?:py|sh))`', sections) if n in names)

role, used_by = {}, collections.defaultdict(list)
for r in rows:
    for f in rowfiles[r['id']]:
        used_by[f].append(r['id'])
for f in files:
    ks = set(kind(byid[i]) for i in used_by[f])
    if 'proof' in ks or 'build' in ks:
        role[f] = 'proof'           # used by a check that proves something (or builds its input)
    elif 'numerical' in ks:
        role[f] = 'numerical'       # used only by numerical checks and figures
    elif 'test' in ks:
        role[f] = 'test'
    elif f in named:
        role[f] = 'archived'        # named for a result in SECTIONS.md/CHECKS.md, run during the research, no row
    else:
        role[f] = 'exploration'     # not used by any check and not named for a result
with open(os.path.join(HERE, 'review', 'FILES.tsv'), 'w') as out:
    out.write('file\trole\tlines\trows\n')
    for f in files:
        p = os.path.join(HERE, f) if f.startswith('data/') else os.path.join(CODE, f)
        n = sum(1 for _ in open(p, errors='replace')) if not f.endswith('.pkl') else 0
        out.write(f'{f}\t{role[f]}\t{n}\t{",".join(sorted(used_by[f]))}\n')
with open(os.path.join(HERE, 'review', 'PROOF_MAP.tsv'), 'w') as out:
    out.write('id\tkind\ttier\tminutes\tresults\tfiles\tpython_lines\tbuilds\n')
    for r in rows:
        fs = sorted(rowfiles[r['id']])
        n = sum(sum(1 for _ in open(os.path.join(CODE, f), errors='replace')) for f in fs if f.endswith('.py'))
        out.write(f'{r["id"]}\t{kind(r)}\t{r["tier"]}\t{r["minutes"]}\t{r["results"]}\t{" ".join(fs)}\t{n}\t{",".join(sorted(blds[r["id"]]))}\n')
c = collections.Counter(role.values())
lines = collections.Counter()
for f in files:
    if f.endswith('.py'):
        lines[role[f]] += sum(1 for _ in open(os.path.join(CODE, f), errors='replace'))
print('files by role:', dict(c))
print('python lines by role:', dict(lines))
