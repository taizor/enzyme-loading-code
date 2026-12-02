"""Independent verifier for the tier-letter algebra of the two-enzyme law (Phase C2, v2.8: C3A, C3B, C3C).

    python3 review/verifiers/verify_letter_algebra.py [--only SECTION,SECTION]

Reads lib/letters.py, lib/rootpoly.py, lib/transfer.py, lib/compose.py, lib/modkernel.py, lib/exact.py and
research/TIER_LETTER_DATABASE.json; nothing under code/, no pickles.

Sections
  HULL     C3A (notes/POSITION_HULL_LEMMA.md): the hexagon of a two-kinase step is Delta_1 - Delta_1 (exact vertex sets);
           the translation identity y(T_k) + c = sum_{i<=k} p_i + sum_{i>k} q_i (symbolic, n = 1..6); every species of
           four Theorem 25 networks has the law and row vectors of its column template (symbolic in v, alpha); every
           entry of every local letter has degree <= 1 in each position block and in kappa (block affinity); translation
           invariance of every letter (first and middle tiers: kappa and all positions shifted together; last tier:
           all positions shifted).
  GAUGE    C3B (notes/TRANSFER_SIGN_GAUGE.md): the closed form of D; every local letter equals the Laplace form of
           Lemma S52 (determinants of submatrices, no wedges); the letters of the Theorem S53 rule (implemented from the
           text of its proof) equal D (ours) D; D = 1 at the initial and final states; the printed t-dependent factor
           disagrees with D(s_in) D(s_out) on some nonzero entries (the corrected statement).
  LETTERS  C3C: monomial completeness (every variable list with at most 5 columns outside the enumeration has the zero
           letter); the vertex letters regenerated and compared with the database as normalized sets, with IDs and
           provenance (79 + 728 + 271 = 1,078).
Writes review/out/ledger_letters.json unless --only is given.
"""
import itertools, json, os, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import letters as L

ONLY = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else None
SECTIONS = ['HULL', 'GAUGE', 'LETTERS']
led = []
t00 = time.time()
run = lambda sec: ONLY is None or sec in ONLY
SYM = {typ: [(vl, L.symbolic_vars(typ, vl)) for vl in L.monomials(typ)] for typ in ('first', 'mid', 'last')}
CACHE = {}


def sym_letter(typ, i):
    if (typ, i) not in CACHE:
        CACHE[(typ, i)] = L.letter(typ, SYM[typ][i][1])
    return CACHE[(typ, i)]


def same(A, B):
    return set(A) == set(B) and all(sp.expand(A[k] - B[k]) == 0 for k in A)


# ---------------------------------------------------------------- HULL
if run('HULL'):
    from rootpoly import vertices
    tri = [(0, 0), (1, 0), (0, 1)]
    diffs = {(a[0] - b[0], a[1] - b[1]) for a in tri for b in tri}
    hexv = {(q[0], q[1]) for q in vertices(3)}                 # (v_a, v_b) of the roots of P_3: q = (v_a, v_b, -(v_a + v_b))
    check(hexv == diffs - {(0, 0)} and len(hexv) == 6, 'hexagon = Delta_1 - Delta_1: the 6 vertices are the nonzero differences')
    check(all(abs(a) <= 1 and abs(b) <= 1 and abs(a + b) <= 1 for a, b in diffs), 'differences inside the hexagon')
    check(set(vertices(2)) == {(Fraction(1), Fraction(-1)), (Fraction(-1), Fraction(1))}, 'one-route step: [-1, 1] = [0,1] - [0,1]')
    for nn in range(1, 7):
        p = [sp.symbols(f'p{i}_0:2') for i in range(nn)]; q = [sp.symbols(f'q{i}_0:2') for i in range(nn)]
        c = [sum(q[i][r] for i in range(nn)) for r in range(2)]
        for k in range(nn + 1):
            y = [sum((p[i][r] - q[i][r] for i in range(k)), 0) for r in range(2)]
            rhs = [sum((p[i][r] for i in range(k)), 0) + sum((q[i][r] for i in range(k, nn)), 0) for r in range(2)]
            check(all(sp.expand(y[r] + c[r] - rhs[r]) == 0 for r in range(2)), f'translation identity n = {nn}, k = {k}')
    nt = sum(L.check_templates(ns) for ns in [(2, 2), (1, 3, 2), (2, 2, 2), (3, 1, 2, 2)])
    nm = 0
    for typ in ('first', 'mid', 'last'):
        for i, (vl, vs) in enumerate(SYM[typ]):
            M = sym_letter(typ, i)
            blocks = [v[2] for v in vs if v[2] is not None] + ([vs[0][3]] if typ != 'last' and vs and vs[0][3] else [])
            if typ != 'last' and not vs:
                blocks = []
            for e in M.values():
                for b in blocks:
                    check(sp.Poly(e, *b).total_degree() <= 1, f'block affinity {typ} {vl}')
            # translation invariance
            cs = sp.symbols('c0:2')
            m = 1 if typ == 'first' else 2
            sub = {}
            for v in vs:
                if v[2] is not None:
                    sub.update({v[2][r]: v[2][r] + cs[r] for r in range(m)})
            if typ != 'last':
                sub.update({sp.Symbol(f'k{r}'): sp.Symbol(f'k{r}') + cs[r] for r in range(m)})
            M2 = {k: sp.expand(e.xreplace(sub)) for k, e in M.items()}
            check(same(M, {k: e for k, e in M2.items() if e != 0}), f'translation invariance {typ} {vl}')
            nm += 1
    led += [dict(id='C3A-HULL', status='ANALYTIC_PROOF', what='position hull lemma (notes/POSITION_HULL_LEMMA.md)'),
            dict(id='C3A-CHECK', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                 what=f'hexagon = Delta - Delta; translation identity n = 1..6; {nt} species templates in 4 networks; '
                      f'block affinity and translation invariance of {nm} local letters')]
    print(f'HULL  hexagon, translation, {nt} templates, {nm} letters affine and invariant ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- GAUGE
if run('GAUGE'):
    check(all(L.gauge(s) == L.gauge_closed(s) for s in L.STATES), 'D(s) = (-1)^((j-1)(u+pi))')
    check(sorted(L.sbits(s) for s in L.STATES if L.gauge(s) < 0) == ['011110', '101110', '110011', '110101'], 'the four states with D = -1')
    check(L.gauge(L.INIT) == 1 and L.gauge(L.FINAL) == 1, 'D = 1 at the initial and final states')
    nl = nent = disagree = 0
    for typ in ('first', 'mid', 'last'):
        for i, (vl, vs) in enumerate(SYM[typ]):
            M = sym_letter(typ, i)
            check(same(M, L.letter_laplace(typ, vs)), f'ours = Lemma S52 (Laplace form): {typ} {vl}')
            check(same(L.to_s53(M), L.letter_s53_text(typ, vs)), f'Theorem S53 rule = D ours D: {typ} {vl}')
            for (si, so) in M:
                a, a2 = si[2] + si[5], so[2] + so[5]
                for t in (1, 2):
                    if (-1) ** (((t - 1) * (a2 - a) - a2) % 2) != L.gauge(si) * L.gauge(so):
                        disagree += 1
                nent += 1
            nl += 1
    check(disagree > 0, 'the printed factor of Theorem S53 (i) is not the letter-wise relation')
    # words: a random product of symbolic-free letters (vertex letters at n = 2, W = 5) in both conventions
    lets = {typ: [Lt for Lt in L.vertex_letters(typ).values()] for typ in ('first', 'mid', 'last')}
    import random
    rnd = random.Random(3)

    def apply(vec, Lt):
        out = {}
        for (si, so), e in Lt.items():
            if si in vec:
                out[so] = out.get(so, 0) + vec[si] * e.subs({L.W: 5, L.n: 2})
        return out
    for _ in range(60):
        word = [rnd.choice(lets['first'])[0]] + [rnd.choice(lets['mid'])[0] for _ in range(rnd.randint(0, 3))] + [rnd.choice(lets['last'])[0]]
        v1, v2 = {L.INIT: 1}, {L.INIT: 1}
        for k, Lt in enumerate(word):
            v1, v2 = apply(v1, Lt), apply(v2, L.to_s53(Lt))
            if k < len(word) - 1:
                check(all(sp.simplify(v2.get(s, 0) - L.gauge(s) * v1.get(s, 0)) == 0 for s in L.STATES), 'prefix values differ by D(s)')
        check(v1.get(L.FINAL, 0) == v2.get(L.FINAL, 0), 'word values agree')
    led += [dict(id='C3B-GAUGE', status='ANALYTIC_PROOF', what='transfer sign gauge (notes/TRANSFER_SIGN_GAUGE.md)'),
            dict(id='C3B-CHECK', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                 what=f'{nl} local letters: ours = Lemma S52 (Laplace), Theorem S53 rule = D ours D; {disagree} of {2 * nent} '
                      f'(entry, t) pairs contradict the printed factor; 60 random words, prefixes differ by D')]
    print(f'GAUGE {nl} letters, {nent} entries; printed factor contradicted {disagree} times ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- LETTERS
if run('LETTERS'):
    db = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
    tot = 0; ncomp = 0
    for typ in ('first', 'mid', 'last'):
        kinds = L.KINDS[typ]
        items = [(k, 1) for k in kinds] + [(k, 2) for k in kinds if k not in L.UNIQ]
        allowed = {tuple(sorted(vl)) for vl in L.monomials(typ, 4)}
        for size in range(1, 6):
            for ms in itertools.combinations_with_replacement(items, size):
                if sum(p for _, p in ms) > 5:
                    continue
                key = tuple(sorted(ms))
                if key in allowed:
                    continue
                M = L.letter(typ, L.symbolic_vars(typ, list(ms)))
                check(not M, f'completeness: {typ} {ms} has a nonzero letter but is not enumerated')
                ncomp += 1
        lets, prov, zm, zc = L.vertex_letters_full(typ)
        rows = db['types'][typ]
        check(len(rows) == len(lets), f'{typ}: number of letters')
        stored = {}
        for r in rows:
            Lt = {(tuple(map(int, a)), tuple(map(int, b))): L.terms_expr(t) for a, b, t in r['entries']}
            stored[L.canon(Lt)] = r
        check(set(stored) == set(lets), f'{typ}: regenerated vertex letters = database (normalized sets)')
        for k, r in stored.items():
            check(sorted([[list(x) for x in vl], [list(c) for c in ch]] for vl, ch in prov[k]) == sorted(r['provenance']), f'{typ} {r["id"]}: provenance')
            check(r['nnz'] == len(lets[k]), f'{typ} {r["id"]}: nnz')
        check(sorted(r['id'] for r in rows) == [f'{typ}-{i:03d}' for i in range(len(rows))], f'{typ}: IDs')
        tot += len(lets)
        print(f'LETTERS {typ}: {ncomp} non-enumerated lists vanish (cumulative); {len(lets)} vertex letters = database ({time.time() - t00:.0f}s)', flush=True)
    check(tot == 1078, '79 + 728 + 271 vertex letters')
    led += [dict(id='C3C-MONOMIALS', status='ANALYTIC_PROOF', what='monomial completeness (columns <= 4, powers, carrier exclusivity)'),
            dict(id='C3C-LETTERS', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                 what=f'{ncomp} variable lists outside the enumeration vanish; 1,078 vertex letters regenerated = TIER_LETTER_DATABASE')]

if ONLY is None:
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_letters.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
else:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
