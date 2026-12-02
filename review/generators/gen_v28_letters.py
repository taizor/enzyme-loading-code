"""v2.8 (C3C) data: the tier-letter database and its companions, from the independent generator lib/letters.py.

    python3 review/generators/gen_v28_letters.py [path of the archived ksp_vletters.pkl]

Writes research/TIER_LETTER_DATABASE.json, LETTER_EQUIVALENCE_CLASSES.json, UNIVERSAL_MONOMIAL_PATTERNS.json,
ROOT_TO_POSITION_HULL_LEMMA.json, POSITION_BLOCK_AFFINITY.json, TRANSFER_SIGN_GAUGE.json. Letters are stored in our sign
convention (= Lemma S52; notes/TRANSFER_SIGN_GAUGE.md); polynomials in W, n as [deg_W, deg_n, integer coefficient] lists.
The optional pickle (made by the archived code/ksp_vletters.py) is read only to record the old letter index of each
letter (old_id), after the conversion to the convention of Theorem S53; the comparison is a data statement, not part of
any verifier. Generator flags are added by gen_v28_cones.py.
"""
import json, os, pickle, sys
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import letters as L

rd = os.path.join(R_, 'research')
dump = lambda name, obj: json.dump(obj, open(os.path.join(rd, name + '.json'), 'w'), indent=1)
OLD = sys.argv[1] if len(sys.argv) > 1 else '/tmp/old/code/ksp_vletters.pkl'
old = pickle.load(open(OLD, 'rb')) if os.path.exists(OLD) else None

db = dict(version='v2.8', convention='ours = Lemma S52 (global inversion count); Theorem S53 letters = D(s_in) D(s_out) times these, '
          'D(s) = (-1)^((j-1)(u+pi)); notes/TRANSFER_SIGN_GAUGE.md',
          state_bits='(k, p, u; z_k, z_p, pi) as in Lemma S52; first-tier letters start at (0,0,1; 0,0,1)',
          polynomial_format='[deg_W, deg_n, coefficient], integer coefficients', domain='n >= 1, W >= 2n - 1',
          monomial_format='[[kind, power], ...]; kinds X (non-top form), C0, C1 (complexes of route 0 = K on the first tier, '
                          'route 0 = upstream top form and route 1 = K otherwise), FC (complex of P), uK, uP, uT (free parts)',
          corner_format='one corner per position block (variables with a position, in monomial order), then kappa (first, middle '
                        'tiers), each in units of n: first tier [0] or [1], others [0,0], [1,0], [0,1]',
          types={})
eq = dict(version='v2.8', note='letters equal as matrices (identical (monomial, corner) values); every provenance listed', types={})
mon = dict(version='v2.8', status='proved (notes/POSITION_HULL_LEMMA.md, letters.py docstring) and exact-finite (verify_letter_algebra.py LETTERS)',
           rules=['at most 4 columns (4-dimensional law and row spaces of a tier)', 'X, uK, uP, uT at most once (one column; two X '
                  'variables share the law U)', 'a complex has power 1 or 2 (own column, carrier column)', 'at most one doubled '
                  'complex per enzyme (one carrier column)'], types={})
for typ in ('first', 'mid', 'last'):
    lets, prov, zm, zc = L.vertex_letters_full(typ)
    keys = sorted(lets)
    oldmap = {}
    if old is not None:
        okeys = {L.canon(Lt): i for i, (Lt, _) in enumerate(old[typ])}
        oldmap = {k: okeys.get(L.canon(L.to_s53(lets[k]))) for k in keys}
    rows = []
    for i, k in enumerate(keys):
        Lt = lets[k]
        rows.append(dict(id=f'{typ}-{i:03d}', entries=[[L.sbits(si), L.sbits(so), L.poly_terms(v)] for (si, so), v in sorted(Lt.items())],
                         nnz=len(Lt), degrees=sorted({(L.degree(si), L.degree(so)) for si, so in Lt}),
                         provenance=[[[list(x) for x in vl], [list(c) for c in ch]] for vl, ch in prov[k]],
                         old_id=oldmap.get(k)))
    db['types'][typ] = rows
    eq['types'][typ] = [dict(id=r['id'], size=len(r['provenance'])) for r in rows]
    allm = L.monomials(typ)
    mon['types'][typ] = dict(monomials=len(allm), nonzero=len(allm) - len(zm), zero=len(zm),
                             zero_monomials=[[list(x) for x in vl] for vl in zm], vertex_letters=len(keys),
                             corner_choices=sum(len(p) for p in prov.values()))
    if old is not None:
        mon['types'][typ]['archived_comparison'] = dict(old=len(old[typ]), matched=sum(v is not None for v in oldmap.values()),
                                                        sets_equal=sorted(v for v in oldmap.values() if v is not None) == list(range(len(old[typ]))))
    print(typ, len(keys), 'old matched', sum(v is not None for v in oldmap.values()) if old else '-')
dump('TIER_LETTER_DATABASE', db)
dump('LETTER_EQUIVALENCE_CLASSES', eq)
dump('UNIVERSAL_MONOMIAL_PATTERNS', mon)
dump('ROOT_TO_POSITION_HULL_LEMMA', dict(
    id='C3A-HULL', status='proved; exact-finite checks (verify_letter_algebra.py HULL)', note='notes/POSITION_HULL_LEMMA.md',
    statement='hexagon of a two-kinase step = Delta_1 - Delta_1; with v_i = p_i - q_i and c = sum q_i, every translated position '
              'y(T_k) + c = sum_{i<=k} p_i + sum_{i>k} q_i and kappa + c lie in n Delta_1; letters are translation invariant',
    domain='every tier of a Theorem 25 path, every n', sets=dict(A='exactly realizable positions', B='correlated translated positions',
    C='independent hull, product of n Delta_1'), use='safe side only (vertex letters); a negative value at a vertex of C is not a wrong-sign state',
    dependencies=['ROOT_POLYTOPE_LEMMA', 'GENERAL_KERNEL_LEMMA', 'EXTERIOR_TRANSFER_THEOREM'], later_use='C3D cone certificates, C6'))
dump('POSITION_BLOCK_AFFINITY', dict(
    id='C3A-AFF', status='proved; exact-finite (all local monomials, verify_letter_algebra.py HULL)', note='notes/POSITION_HULL_LEMMA.md',
    statement='each letter entry has total degree <= 1 in each position block and in kappa (rank-one update Pt -> Pt + w)',
    dependencies=['C3A-HULL'], later_use='vertex substitution of Lemma S55'))
dump('TRANSFER_SIGN_GAUGE', dict(
    id='C3B-GAUGE', status='proved; exact-finite (every local monomial, verify_letter_algebra.py GAUGE)', note='notes/TRANSFER_SIGN_GAUGE.md',
    statement='ours = Lemma S52 letter by letter; Theorem S53 = D ours D with D(s) = (-1)^((j-1)(u+pi)), t-free; full words agree; '
              'prefixes to s differ by D(s); partial paths a -> b by D(a) D(b)',
    minus_states=[L.sbits(s) for s in L.STATES if L.gauge(s) < 0], dependencies=['EXTERIOR_TRANSFER_THEOREM'],
    correction='Theorem S53 proof (i): the printed factor (-1)^((t-1)(a\'-a)-a\') replaced by D(s_in) D(s_out) (manuscript v2.8)',
    later_use='all v2.8 data are in our convention'))
