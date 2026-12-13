"""Negative tests of the fail-closed dependency closure deps/closure.py (v2.26, Priority A; v2.31: self-cycles of ROUTE and
PARTWISE, cycles through ROUTE and through replacements, cycles in the main-text closure, a crash is never a rejection): an unknown result, an unregistered
obligation, a cycle, a ROUTE over a non-independent obligation, a replacement by a missing id, a context override for a missing
edge, an override without a reason, a missing statement owner. Each damage must be refused (NOT CLOSED); the undamaged copy must
be STRUCTURE CLOSED.

    python3 review/tests/test_deps.py
"""
import glob, importlib.util, os, shutil, sys, tempfile
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load(T):
    spec = importlib.util.spec_from_file_location('closure_t', os.path.join(R, 'deps', 'closure.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    m.D, m.R_ = os.path.join(T, 'deps'), T
    return m


def copy():
    T = tempfile.mkdtemp()
    os.makedirs(os.path.join(T, 'deps')); os.makedirs(os.path.join(T, 'out'))
    os.makedirs(os.path.join(T, 'notes'))
    shutil.copy(os.path.join(R, 'notes', 'REPLACEMENTS.md'), os.path.join(T, 'notes'))
    shutil.copy(os.path.join(R, 'out', 'RUN.json'), os.path.join(T, 'out'))
    for f in ('EDGES.tsv', 'RESULTS.tsv', 'OVERRIDES.tsv', 'REPLACEMENTS.tsv', 'PARTS.tsv'):
        shutil.copy(os.path.join(R, 'deps', f), os.path.join(T, 'deps', f))
    for f in ('STATEMENTS.tsv', 'OBLIGATIONS.tsv', 'PREMISES.tsv', 'PREMISE_IDS.tsv', 'EVIDENCE.tsv', 'ledger.py'):
        shutil.copy(os.path.join(R, f), os.path.join(T, f))
    for f in glob.glob(os.path.join(R, 'out', 'ledger_*.json')):
        shutil.copy(f, os.path.join(T, 'out'))
    return T


def edit(T, rel, old, new, count=1):
    p = os.path.join(T, rel)
    s = open(p).read()
    assert old in s, (rel, old)
    open(p, 'w').write(s.replace(old, new, count))


def drop_line(T, rel, prefix):
    p = os.path.join(T, rel)
    L = open(p).read().split('\n')
    assert sum(l.startswith(prefix) for l in L) == 1, (rel, prefix)
    open(p, 'w').write('\n'.join(l for l in L if not l.startswith(prefix)))


def app(T, rel, line):
    open(os.path.join(T, rel), 'a').write(line + '\n')


def forged_record(T):
    import hashlib
    app(T, 'deps/OVERRIDES.tsv', 'REPLACED\tP103_verify\t-\tS137-RULE\tforged')
    h = hashlib.sha256(open(os.path.join(T, 'notes', 'REPLACEMENTS.md'), 'rb').read()).hexdigest()
    app(T, 'deps/REPLACEMENTS.tsv', f'P103_verify\tS88\tS137-RULE\tSAME\tnotes/REPLACEMENTS.md#P170\t{h}')


def forged_note(T):
    import hashlib
    app(T, 'notes/REPLACEMENTS.md', '\n## P103_verify\nP103_verify S88 S137-RULE: S137 IMPLIES S88.\n')
    h = hashlib.sha256(open(os.path.join(T, 'notes', 'REPLACEMENTS.md'), 'rb').read()).hexdigest()
    app(T, 'deps/OVERRIDES.tsv', 'REPLACED\tP103_verify\t-\tS137-RULE\tforged')
    app(T, 'deps/REPLACEMENTS.tsv', f'P103_verify\tS88\tS137-RULE\tUSES\tnotes/REPLACEMENTS.md#P103_verify\t{h}')


def stale(T):
    p = os.path.join(T, 'out', 'ledger_s137.json')
    s = open(p).read()
    open(p, 'w').write(s.replace('"S137-RULE"', '"S137-RULE" ', 1))


def duplicate(T):
    import hashlib, json
    p = os.path.join(T, 'out', 'ledger_s141.json')
    d = json.load(open(p)); d.append({'id': 'S137-RULE', 'status': 'ANALYTIC_PROOF', 'what': 'duplicate'})
    json.dump(d, open(p, 'w'))
    rp = os.path.join(T, 'out', 'RUN.json'); r = json.load(open(rp))
    for v in r['verifiers']:
        for rel in list(v.get('outputs', {})):
            if rel.endswith('ledger_s141.json'):
                v['outputs'][rel] = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    json.dump(r, open(rp, 'w'))


CASES = [
    ('self-loop S151 -> S151', lambda T: app(T, 'deps/EDGES.tsv', 'S151\tS151\tdamage'), 'self-loop'),
    ('replacement P103_verify -> S137-RULE without a record', lambda T: app(T, 'deps/OVERRIDES.tsv', 'REPLACED\tP103_verify\t-\tS137-RULE\tdamage'), 'no audited replacement record'),
    ('replacement with a record pointing to another section', forged_record, 'does not name'),
    ('USES replacement although S88 has users without a route', forged_note, 'without an independent route'),
    ('stale ledger output', stale, 'stale or unrecorded ledger output'),
    ('duplicate ledger id', duplicate, 'duplicate ledger id'),
    ('cyclic part-level dependencies', lambda T: app(T, 'deps/PARTS.tsv', 'S143(c)\tS146(c)\tdamage'), 'part-level dependencies are cyclic'),
    ('ROUTE with an unknown dependency', lambda T: app(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS137\tS999\tS137-RULE\tdamage'), 'unknown dependency S999'),
    ('audit note changed after the record', lambda T: app(T, 'notes/REPLACEMENTS.md', 'edited'), 'missing or changed'),
    ('edge to an unknown result', lambda T: app(T, 'deps/EDGES.tsv', 'S151\tS999\tdamage'), 'unknown result S999'),
    ('obligation not registered', lambda T: edit(T, 'STATEMENTS.tsv', '\tP159\t', '\tP159,P999\t'), 'P999'),
    ('cycle', lambda T: app(T, 'deps/EDGES.tsv', 'S61\tS151\tdamage'), 'cycle'),
    # v2.29 log: the earlier damage 'ROUTE S88 over P103_verify' became inappropriate when P103_verify was proved (v2.28):
    # it was not rejected because the obligation is no longer open. Replaced by a ROUTE over P13_faces (archived run only).
    # v2.30: P13_faces became a cross-check (its unsafe sides follow from T18_unsafe), so ROUTE 13 is now rejected for another
    # reason; the damage uses a needed obligation that is still not independent (P131, RERUN_VERIFIED; result S109).
    ('ROUTE over an open obligation', lambda T: app(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS109\t-\t-\tdamage'), 'ROUTE S109: obligation P131 is not independent'),
    ('replacement by a missing id', lambda T: app(T, 'deps/OVERRIDES.tsv', 'REPLACED\tP103_verify\t-\tNO-SUCH-ID\tdamage'), 'NO-SUCH-ID'),
    ('context for a missing edge', lambda T: app(T, 'deps/OVERRIDES.tsv', 'CONTEXT\tS151\tS1\t-\tdamage'), 'no such edge'),
    ('override without a reason', lambda T: app(T, 'deps/OVERRIDES.tsv', 'CONTEXT\tS151\tS88\t-\t '), 'without a reason'),
    ('a needed obligation without a statement', lambda T: edit(T, 'STATEMENTS.tsv', 'P159', 'P15x'), 'P15x'),
    ('a ROUTE id that is not proved', lambda T: app(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS136\t-\tS88-OPEN\tdamage'), 'S88-OPEN'),
    # v2.31 (external audit): closure.py dropped a self-reference of a ROUTE silently (G[a] = new - {a}); now refused
    ('ROUTE direct self-cycle S88 -> ..., S88', lambda T: edit(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS88\tS55,S82,S83,S84\t', 'ROUTE\tS88\tS55,S82,S83,S84,S88\t'),
     ['ROUTE S88: self-dependency']),
    ('ROUTE indirect cycle S88 -> S135 -> S88', lambda T: (edit(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS88\tS55,S82,S83,S84\t', 'ROUTE\tS88\tS55,S82,S83,S84,S135\t'),
                                                          edit(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS135\t-\t', 'ROUTE\tS135\tS88\t')),
     ['cycle among', "'S135'", "'S88'"]),
    ('cycle through a replacement: S148 (P170 replaced by S150) and ROUTE S150 -> S148', lambda T: edit(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS150\t-\t-\t', 'ROUTE\tS150\tS148\t-\t'),
     ['cycle among', "'S148'", "'S150'"]),
    ('PARTWISE self-dependency S143 -> S143', lambda T: app(T, 'deps/OVERRIDES.tsv', 'PARTWISE\tS143\tS143\t-\tdamage'), ['PARTWISE S143 -> S143: self-dependency']),
    ('ROUTE given twice', lambda T: app(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS88\tS55\tS88_route\tdamage'), ['ROUTE S88: given twice']),
    ('cycle in the main-text closure (CONTEXT 13 -> 15 removed)', lambda T: drop_line(T, 'deps/OVERRIDES.tsv', 'CONTEXT\t13\t15\t'),
     ['cycle among', "'13'", "'15'"]),
]

if __name__ == '__main__':
    T = copy()
    errs, _, _ = load(T).run(quiet=True)
    ok = not errs
    print('undamaged copy:', 'STRUCTURE CLOSED' if ok else f'NOT CLOSED {errs[:3]}')
    shutil.rmtree(T)
    nrej = 0
    for name, dmg, msg in CASES:
        T = copy()
        dmg(T)
        try:
            errs, _, _ = load(T).run(quiet=True)
            need = msg if isinstance(msg, list) else [msg]        # v2.31: every part must occur in one error
            hit = any(all(m in e for m in need) for e in errs)
        except Exception as e:                     # a crash is never a rejection (v2.31)
            errs, hit = [repr(e)], False
        print(('REJECTED (ok)  ' if hit else 'NOT REJECTED  ') + name + ('' if hit else f'  {errs[:2]}'))
        nrej += hit
        shutil.rmtree(T)
    print(f'{nrej} of {len(CASES)} damaged inputs rejected')
    sys.exit(0 if ok and nrej == len(CASES) else 1)
