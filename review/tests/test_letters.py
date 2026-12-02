"""Negative tests of the v2.8 verifiers (letter algebra, generator cones, levels, prefix end, word grammar).

    python3 review/tests/test_letters.py

Each case copies the verifiers, review/lib and the data they read to a temporary folder, damages one definition or one
datum, and requires a deliberate rejection (VerificationError with the expected message) from the verifier it affects.
"""
import json, os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json', 'certificates/prefix_end.json']


def lib(fname, a, b):
    def f(T):
        p = os.path.join(T, 'lib', fname); s = open(p).read()
        assert a in s, f'test setup: {a[:60]}'
        open(p, 'w').write(s.replace(a, b, 1))
    return f


def data(fname, fn):
    def f(T):
        p = os.path.join(T, fname); d = json.load(open(p)); fn(d); json.dump(d, open(p, 'w'))
    return f


def verif(fname, a, b):
    def f(T):
        p = os.path.join(T, 'verifiers', fname); s = open(p).read()
        assert a in s, f'test setup: {a[:60]}'
        open(p, 'w').write(s.replace(a, b, 1))
    return f


def first_cert(d, typ='mid'):
    return d['types'][typ]['certificates'][sorted(d['types'][typ]['certificates'])[0]]


def mul_den_num(c, poly):
    """multiply den and every num by an integer polynomial given as terms (keeps the identity)"""
    def m(tl):
        out = {}
        for x, y, cc in tl:
            for x2, y2, c2 in poly:
                out[(x + x2, y + y2)] = out.get((x + x2, y + y2), 0) + cc * c2
        return [[x, y, v] for (x, y), v in sorted(out.items()) if v]
    c['den'] = m(c['den']); c['num'] = [m(t) for t in c['num']]


def swap_entries(d):
    r = d['types']['mid']
    r[0]['entries'] = r[1]['entries']


def dup_row(d):
    r = d['types']['first']
    r[-1] = dict(r[0], id=r[-1]['id'])


def wrong_ref(d):
    T = d['types']['last']
    non = sorted(T['certificates'])[1]
    first_cert(d, 'last')['support'][0] = non


def flip(d):
    c = first_cert(d)
    c['num'][0] = [[x, y, -v] for x, y, v in c['num'][0]]


def drop_cert(d):
    del d['certificates'][sorted(d['certificates'])[0]]


def level_mis(d):
    r = next(r for r in d['types']['mid'] if r['provenance'][0][0])
    r['provenance'][0][0] = r['provenance'][0][0] + [['X', 1]]


CASES = [
    # (description, verifier, --only, damage, expected message)
    ('a hull vertex missing (corner (0, n) dropped)', 'verify_letter_algebra.py', 'LETTERS',
     lib('letters.py', "return [(0,), (1,)] if typ == 'first' else [(0, 0), (1, 0), (0, 1)]",
         "return [(0,), (1,)] if typ == 'first' else [(0, 0), (1, 0)]"), 'number of letters'),
    ('a non-affine position term', 'verify_letter_algebra.py', 'HULL',
     lib('letters.py', "row[z] = row.get(z, 0) + y[r] - kap[r]", "row[z] = row.get(z, 0) + y[r] ** 2 - kap[r]"), 'template'),
    ('the carrier factor W dropped', 'verify_letter_algebra.py', 'LETTERS',
     lib('letters.py', "return [({'U': 1, lk: 1}, own, 1), ({lk: 1}, {zk: 1}, W)]", "return [({'U': 1, lk: 1}, own, 1), ({lk: 1}, {zk: 1}, 1)]"),
     'number of letters'),
    ('doubled complexes not enumerated (squares missing)', 'verify_letter_algebra.py', 'LETTERS',
     lib('letters.py', "for dbl in itertools.product(*[(False, True) if cnt[k] >= 2 else (False,) for k in cpx]):",
         "for dbl in itertools.product(*[(False,) for k in cpx]):"), 'completeness'),
    ('one-sided gauge flip (rows only)', 'verify_letter_algebra.py', 'GAUGE',
     lib('letters.py', "return perm_sign(laws, ['K', 'P', 'U']) * perm_sign(rows, ['zK', 'zP', 'Pt'])",
         "return perm_sign(rows, ['zK', 'zP', 'Pt'])"), 'D(s) = '),
    ('closed form of the gauge with j instead of j - 1', 'verify_letter_algebra.py', 'GAUGE',
     lib('letters.py', "return (-1) ** ((j - 1) * (s[2] + s[5]))", "return (-1) ** (j * (s[2] + s[5]))"), 'D(s) = '),
    ('initial state changed', 'verify_letter_algebra.py', 'GAUGE',
     lib('letters.py', "INIT, FINAL = (0, 0, 1, 0, 0, 1), (1, 1, 1, 1, 1, 1)", "INIT, FINAL = (1, 0, 0, 1, 0, 0), (1, 1, 1, 1, 1, 1)"),
     'VerificationError'),
    ('S53 rule with the outgoing u, pi sign dropped', 'verify_letter_algebra.py', 'GAUGE',
     lib('letters.py', "out[(si, so)] = (-1) ** (eL + eR + so[2] + so[5]) * tot", "out[(si, so)] = (-1) ** (eL + eR) * tot"),
     'Theorem S53 rule'),
    ('a letter duplicated in the database', 'verify_letter_algebra.py', 'LETTERS',
     data('research/TIER_LETTER_DATABASE.json', dup_row), 'database'),
    ('same-count substitution of a letter', 'verify_letter_algebra.py', 'LETTERS',
     data('research/TIER_LETTER_DATABASE.json', swap_entries), 'database'),
    ('wrong generator reference', 'verify_generator_cones.py', None,
     data('certificates/generator_cones.json', wrong_ref), 'support of generators'),
    ('coefficient sign flipped', 'verify_generator_cones.py', None,
     data('certificates/generator_cones.json', flip), 'VerificationError'),
    ('denominator vanishing at W = 2n - 1', 'verify_generator_cones.py', None,
     data('certificates/generator_cones.json', lambda d: mul_den_num(first_cert(d), [[1, 0, 1], [0, 1, -2], [0, 0, 1]])),
     'denominator'),
    ('coefficient negative at the boundary n = 1', 'verify_generator_cones.py', None,
     data('certificates/generator_cones.json', lambda d: mul_den_num(first_cert(d), [[0, 1, 2], [0, 0, -3]])), 'denominator'),
    ('a certificate missing', 'verify_generator_cones.py', None,
     data('certificates/generator_cones.json', lambda d: d['types']['first']['certificates'].pop(sorted(d['types']['first']['certificates'])[0])),
     'cover exactly'),
    ('level misclassified (a variable added to a provenance)', 'verify_levels.py', None,
     data('research/TIER_LETTER_DATABASE.json', level_mis), 'with k ='),
    ('prefix-end certificate missing', 'verify_prefix_end.py', None, data('certificates/prefix_end.json', drop_cert), '727'),
    ('uncovered grammar class (Theorem S88 removed)', 'verify_word_grammar.py', None,
     verif('verify_word_grammar.py', "out.append('S88')", "pass"), 'uncovered'),
]


def run(case):
    desc, script, only, damage, msg = case
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'research', 'certificates', 'out'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', script), os.path.join(T, 'verifiers'))
        for f in os.listdir(os.path.join(R_, 'lib')):
            if f.endswith('.py'):
                shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        for f in DATA:
            shutil.copy(os.path.join(R_, f), os.path.join(T, f))
        damage(T)
        cmd = [sys.executable, '-I', '-B', os.path.join(T, 'verifiers', script)] + (['--only', only] if only else [])
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=1800)
        out = r.stdout + r.stderr
        return r.returncode != 0 and 'VerificationError' in out and msg in out, out
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    for c in CASES:
        ok, out = run(c)
        bad += not ok
        print(f'{"REJECTED (ok)" if ok else "NOT REJECTED"}  {c[0]}', flush=True)
        if not ok:
            print(out[-800:])
    print(f'\n{len(CASES) - bad} of {len(CASES)} damaged inputs rejected')
    sys.exit(1 if bad else 0)
