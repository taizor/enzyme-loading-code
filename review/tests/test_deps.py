"""Negative tests of the fail-closed dependency closure deps/closure.py (v2.26, Priority A): an unknown result, an unregistered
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
    for f in ('EDGES.tsv', 'RESULTS.tsv', 'OVERRIDES.tsv'):
        shutil.copy(os.path.join(R, 'deps', f), os.path.join(T, 'deps', f))
    for f in ('STATEMENTS.tsv', 'OBLIGATIONS.tsv', 'PREMISES.tsv', 'PREMISE_IDS.tsv', 'ledger.py'):
        shutil.copy(os.path.join(R, f), os.path.join(T, f))
    for f in glob.glob(os.path.join(R, 'out', 'ledger_*.json')):
        shutil.copy(f, os.path.join(T, 'out'))
    return T


def edit(T, rel, old, new, count=1):
    p = os.path.join(T, rel)
    s = open(p).read()
    assert old in s, (rel, old)
    open(p, 'w').write(s.replace(old, new, count))


def app(T, rel, line):
    open(os.path.join(T, rel), 'a').write(line + '\n')


CASES = [
    ('edge to an unknown result', lambda T: app(T, 'deps/EDGES.tsv', 'S151\tS999\tdamage'), 'unknown result S999'),
    ('obligation not registered', lambda T: edit(T, 'STATEMENTS.tsv', '\tP159\t', '\tP159,P999\t'), 'P999'),
    ('cycle', lambda T: app(T, 'deps/EDGES.tsv', 'S61\tS151\tdamage'), 'cycle'),
    ('ROUTE over an open obligation', lambda T: app(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS88\t-\t-\tdamage'), 'ROUTE S88: obligation P103_verify'),
    ('replacement by a missing id', lambda T: app(T, 'deps/OVERRIDES.tsv', 'REPLACED\tP103_verify\t-\tNO-SUCH-ID\tdamage'), 'NO-SUCH-ID'),
    ('context for a missing edge', lambda T: app(T, 'deps/OVERRIDES.tsv', 'CONTEXT\tS151\tS1\t-\tdamage'), 'no such edge'),
    ('override without a reason', lambda T: app(T, 'deps/OVERRIDES.tsv', 'CONTEXT\tS151\tS88\t-\t '), 'without a reason'),
    ('a needed obligation without a statement', lambda T: edit(T, 'STATEMENTS.tsv', 'P159', 'P15x'), 'P15x'),
    ('a ROUTE id that is not proved', lambda T: app(T, 'deps/OVERRIDES.tsv', 'ROUTE\tS136\t-\tS88-OPEN\tdamage'), 'S88-OPEN'),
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
            hit = any(msg in e for e in errs)
        except Exception as e:                     # a crash counts as refusal only if it names the damage
            errs, hit = [repr(e)], msg in repr(e)
        print(('REJECTED (ok)  ' if hit else 'NOT REJECTED  ') + name + ('' if hit else f'  {errs[:2]}'))
        nrej += hit
        shutil.rmtree(T)
    print(f'{nrej} of {len(CASES)} damaged inputs rejected')
    sys.exit(0 if ok and nrej == len(CASES) else 1)
