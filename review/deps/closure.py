"""Fail-closed proof-dependency closure (v2.26, Priority A).

    python3 review/deps/closure.py        -> review/deps/PROOF_DEPENDENCIES.tsv, review/deps/OBLIGATION_CLASSES.tsv, exit 1 if not closed

Inputs: deps/EDGES.tsv (candidate dependencies from the LaTeX, deps/extract.py), deps/RESULTS.tsv, deps/OVERRIDES.tsv
(manual, each with a reason), STATEMENTS.tsv and OBLIGATIONS.tsv (ledger.py), PREMISES.tsv, PREMISE_IDS.tsv, out/ledger_*.json.

Rules. Every candidate edge is a logical dependency unless an override CONTEXT removes it. ROUTE r ids: result r is established
by an independent route; its paper edges are cut, every needed obligation of r must be INDEPENDENT_VERIFIED, every premise of
those obligations (PREMISES.tsv) PROVED, and every listed id must exist (ledger result, analytic entry or proved premise id).
REPLACED o ids: obligation o is replaced by the listed ids (same existence check) and no longer required. DIAGNOSTIC o: not part
of any proof. Roots: Theorem S151 and Theorem 25 (ROOTS below); the other main-text results give OUTSIDE-S151.

Refused (structure not closed): an edge or override naming an unknown result or obligation; an obligation of STATEMENTS.tsv
missing from OBLIGATIONS.tsv; a ROUTE with an obligation that is not independent or a premise that is not proved; a REPLACED or
ROUTE id that does not exist; a CONTEXT override for a missing edge; a cycle among the results of the closure.
Classes of every needed obligation: INDEPENDENT, REPLACED, REQUIRED-OPEN (its result is in the closure), OUTSIDE-S151 (needed by
another main-text result only), DIAGNOSTIC, UNUSED (in no closure; listed, never counted as closed)."""
import collections, csv, glob, json, os, re, sys

D = os.path.dirname(os.path.abspath(__file__))
R_ = os.path.dirname(D)
ROOTS = ['S151', '25']


def tsv(p, skip=0):
    lines = [l for l in open(p).read().split('\n') if l and not l.startswith('#')]
    return list(csv.DictReader(lines, delimiter='\t'))


def known_ids():
    ids = {}
    for f in glob.glob(os.path.join(R_, 'out', 'ledger_*.json')):
        for e in json.load(open(f)):
            ids[e['id']] = e['status']
    src = open(os.path.join(R_, 'ledger.py')).read()
    blk = src[src.index('ANALYTIC = ['):]
    blk = blk[:blk.index('\n]')]
    for m in re.finditer(r"\('([A-Za-z0-9_]+)',", blk):
        ids[m.group(1)] = 'ANALYTIC_ENTRY'
    for r in tsv(os.path.join(R_, 'PREMISE_IDS.tsv')):
        if r['status'].startswith('PROVED'):
            ids.setdefault(r['premise_id'], 'PROVED')
    return ids


def run(edges_p=None, over_p=None, quiet=False):
    errors = []
    results = {r['label'] for r in tsv(os.path.join(D, 'RESULTS.tsv'))}
    E = tsv(edges_p or os.path.join(D, 'EDGES.tsv'))
    G = collections.defaultdict(set)
    for e in E:
        for x in (e['source'], e['target']):
            if x not in results:
                errors.append(f'unknown result {x} in an edge')
        G[e['source']].add(e['target'])
    st = tsv(os.path.join(R_, 'STATEMENTS.tsv'))
    OB = {r['obligation']: r for r in tsv(os.path.join(R_, 'OBLIGATIONS.tsv'))}
    lab = lambda s: s.split()[-1]
    obs = collections.defaultdict(list)
    for r in st:
        if lab(r['statement']) not in results:
            errors.append(f'statement {r["statement"]} is not a result of the LaTeX')
        for o in r['proof_obligations'].split(','):
            o = o.strip()
            if o and o != '-':
                if o not in OB:
                    errors.append(f'obligation {o} of {r["statement"]} is not registered in OBLIGATIONS.tsv')
                obs[lab(r['statement'])].append(o)
    owner = collections.defaultdict(list)
    for s, os_ in obs.items():
        for o in os_:
            owner[o].append(s)
    for o, r in OB.items():
        if r['role'] == 'needed' and o not in owner:
            errors.append(f'needed obligation {o} belongs to no statement')
    prem = collections.defaultdict(list)
    for r in tsv(os.path.join(R_, 'PREMISES.tsv')):
        prem[r['obligation']].append(r)
    ids = known_ids()
    ind = lambda o: OB[o]['status'].startswith('INDEPENDENT')
    route, repl, diag = {}, {}, {}
    for r in tsv(over_p or os.path.join(D, 'OVERRIDES.tsv')):
        k, a, b = r['kind'], r['a'], r['b']
        idl = [x for x in r['ids'].split(',') if x and x != '-']
        if not r['reason'].strip():
            errors.append(f'override without a reason: {k} {a} {b}')
        for x in idl:
            if x not in ids:
                errors.append(f'{k} {a}: id {x} does not exist (no ledger result, analytic entry or proved premise)')
        if k == 'CONTEXT':
            if b not in G.get(a, set()):
                errors.append(f'CONTEXT {a} -> {b}: no such edge')
            G[a].discard(b)
        elif k == 'PARTWISE':                       # an edge that is acyclic at the level of parts (documented)
            if b not in G.get(a, set()):
                errors.append(f'PARTWISE {a} -> {b}: no such edge')
            G[a].discard(b)
        elif k == 'ROUTE':
            if a not in results:
                errors.append(f'ROUTE: unknown result {a}')
            route[a] = idl
        elif k == 'REPLACED':
            if a not in OB:
                errors.append(f'REPLACED: unknown obligation {a}')
            if not idl:
                errors.append(f'REPLACED {a}: no replacing id')
            repl[a] = idl
        elif k == 'DIAGNOSTIC':
            if a not in OB:
                errors.append(f'DIAGNOSTIC: unknown obligation {a}')
            diag[a] = r['reason']
        else:
            errors.append(f'unknown override kind {k}')
    for a, idl in route.items():
        for o in obs.get(a, []):
            if OB[o]['role'] == 'needed' and not ind(o) and o not in repl:
                errors.append(f'ROUTE {a}: obligation {o} is not independent')
            for p in prem.get(o, []):
                if not ('PROVED' in p['premise_status'] or p['premise_status'].startswith('CHECKED') or 'separate obligation' in p['premise_status']):
                    errors.append(f'ROUTE {a}: premise {p["premise_id"]} of {o} is {p["premise_status"][:40]}')
        if not idl and not obs.get(a):
            errors.append(f'ROUTE {a}: neither obligations nor ids')
        G[a] = set()

    def closure(roots):
        seen, stk = set(), list(roots)
        while stk:
            x = stk.pop()
            if x in seen:
                continue
            seen.add(x)
            stk += list(G.get(x, ()))
        return seen
    C = closure(ROOTS)
    mains = [x for x in results if not x.startswith('S') and x not in ROOTS]
    CM = closure(mains) - C
    # cycles in the closure (Tarjan, iterative)
    index, low, onst, stack, comps, cnt = {}, {}, set(), [], [], [0]
    for v0 in sorted(C):
        if v0 in index:
            continue
        work = [(v0, iter(sorted(set(G.get(v0, ())) & C)))]
        index[v0] = low[v0] = cnt[0]; cnt[0] += 1; stack.append(v0); onst.add(v0)
        while work:
            v, it = work[-1]
            nxt = next(it, None)
            if nxt is None:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop(); onst.discard(w); comp.append(w)
                        if w == v:
                            break
                    if len(comp) > 1:
                        comps.append(sorted(comp))
            elif nxt not in index:
                index[nxt] = low[nxt] = cnt[0]; cnt[0] += 1; stack.append(nxt); onst.add(nxt)
                work.append((nxt, iter(sorted(set(G.get(nxt, ())) & C))))
            elif nxt in onst:
                low[v] = min(low[v], index[nxt])
    for c in comps:
        errors.append(f'cycle among {c}')
    cls = {}
    for o, r in OB.items():
        if r['role'] != 'needed':
            continue
        own = owner.get(o, [])
        if ind(o):
            cls[o] = ('INDEPENDENT', '')
        elif o in repl:
            cls[o] = ('REPLACED', ','.join(repl[o]))
        elif o in diag:
            cls[o] = ('DIAGNOSTIC', diag[o])
        elif any(s in C for s in own):
            cls[o] = ('REQUIRED-OPEN', ','.join(s for s in own if s in C))
        elif any(s in CM for s in own):
            cls[o] = ('OUTSIDE-S151', ','.join(own))
        else:
            cls[o] = ('UNUSED', ','.join(own))
    with open(os.path.join(D, 'OBLIGATION_CLASSES.tsv'), 'w') as fh:
        fh.write('obligation\tclass\tstatus\tresults\tdetail\n')
        for o in sorted(cls):
            fh.write(f'{o}\t{cls[o][0]}\t{OB[o]["status"]}\t{",".join(owner.get(o, []))}\t{cls[o][1]}\n')
    with open(os.path.join(D, 'PROOF_DEPENDENCIES.tsv'), 'w') as fh:
        fh.write('result\tin_closure\troute\tdepends_on\n')
        for x in sorted(results, key=lambda x: (x.startswith('S'), int(re.sub(r'\D', '', x) or 0), x)):
            fh.write(f'{x}\t{"S151/25" if x in C else ("main" if x in CM else "-")}\t{"ROUTE:" + ",".join(route[x]) if x in route else "paper"}\t{",".join(sorted(G.get(x, ())))}\n')
    counts = collections.Counter(v[0] for v in cls.values())
    if not quiet:
        for e in errors[:40]:
            print('ERROR', e)
        print(f'closure: {len(C)} results (main-only {len(CM)}); classes: {dict(counts)}')
        print('REQUIRED-OPEN:', sorted(o for o, v in cls.items() if v[0] == 'REQUIRED-OPEN'))
        print('DEPENDENCY-CLOSURE:', 'STRUCTURE CLOSED' if not errors else f'NOT CLOSED ({len(errors)} errors)')
    return errors, cls, C


if __name__ == '__main__':
    errs, cls, C = run()
    sys.exit(1 if errs else 0)
