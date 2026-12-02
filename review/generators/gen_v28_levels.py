"""v2.8 (C4) data: level blocks of the vertex letters, the exterior-duality test, reachability and observability.

    python3 review/generators/gen_v28_levels.py

Writes research/LEVEL_BLOCK_MATRICES.json, EXTERIOR_DUALITY.json, REACHABILITY_BY_LANGUAGE.json,
EXACT_QUOTIENT_CANDIDATES.json. Exact arithmetic (sympy, Fractions); ranks at the rational point n = 3, W = 77/10 are
generic-rank evidence (a lower bound for the generic rank), not a statement for all (n, W).
"""
import json, os, sys
from fractions import Fraction
from collections import Counter, defaultdict
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
import letters as L
import cones as C

rd = os.path.join(R_, 'research')
dump = lambda name, obj: json.dump(obj, open(os.path.join(rd, name + '.json'), 'w'), indent=1)
db = json.load(open(os.path.join(rd, 'TIER_LETTER_DATABASE.json')))
lev = lambda b: int(b[0]) + int(b[1]) + int(b[2])
comp = lambda b: ''.join('1' if c == '0' else '0' for c in b)
S = [L.sbits(s) for s in L.STATES]
LV = {j: [s for s in S if lev(s) == j] for j in range(4)}
NAME = {(1, 1): 'level 1 -> 1', (2, 2): 'level 2 -> 2', (1, 2): 'rise', (2, 1): 'bounce', (0, 1): 'entry from level 0',
        (0, 2): 'entry from level 0', (1, 3): 'exit to final', (2, 3): 'exit to final', (0, 0): 'level 0 -> 0',
        (3, 3): 'final -> final', (1, 0): 'to level 0', (3, 2): 'from final', (0, 3): 'level 0 -> final'}

# ---- level blocks
blocks = dict(version='v2.8', status='exact data', states={j: LV[j] for j in range(4)},
              note='entries as [s_in, s_out, terms]; blocks between levels; ours convention', types={})
kinds = Counter()
for typ in ('first', 'mid', 'last'):
    rows = []
    for r in db['types'][typ]:
        k = sum(int(p) for _, p in r['provenance'][0][0])
        bl = defaultdict(list)
        for a, b, t in r['entries']:
            bl[f'{lev(a)}->{lev(b)}'].append([a, b, t])
        cls = sorted({NAME.get((lev(a), lev(b)), f'{lev(a)}->{lev(b)}') for a, b, t in r['entries']})
        for c in cls:
            kinds[(typ, c)] += 1
        rows.append(dict(id=r['id'], k=k, classes=cls, blocks=bl))
    blocks['types'][typ] = rows
blocks['class_counts'] = {f'{t}: {c}': v for (t, c), v in sorted(kinds.items())}
dump('LEVEL_BLOCK_MATRICES', blocks)

# ---- exterior duality: level-2 block of a one-variable middle letter against its level-1 block under complement maps
ex = lambda t: L.terms_expr(t)
res = {}
for name, f in (('transpose-complement M2[c(s2), c(s1)] = sigma M1[s1, s2]', lambda a, b: (comp(b), comp(a))),
                ('complement M2[c(s1), c(s2)] = sigma M1[s1, s2]', lambda a, b: (comp(a), comp(b)))):
    miss = extra = 0; ratios = Counter(); nlet = 0
    for r in db['types']['mid']:
        if sum(int(p) for _, p in r['provenance'][0][0]) != 1:
            continue
        nlet += 1
        E = {(a, b): ex(t) for a, b, t in r['entries']}
        M1 = {kk: v for kk, v in E.items() if lev(kk[0]) == 1}
        M2 = {kk: v for kk, v in E.items() if lev(kk[0]) == 2}
        img = {f(a, b): v for (a, b), v in M1.items()}
        miss += sum(1 for kk in img if kk not in M2)
        extra += sum(1 for kk in M2 if kk not in img)
        for kk, v in img.items():
            if kk in M2:
                ratios[str(sp.cancel(M2[kk] / v))] += 1
    res[name] = dict(letters=nlet, level1_entries_without_partner=miss, level2_entries_without_partner=extra,
                     ratio_values=len(ratios), most_common_ratios=ratios.most_common(6))
dump('EXTERIOR_DUALITY', dict(
    id='C4-DUAL', status='negative (exact, all one-variable middle letters)',
    statement='Lambda^2 A = A* and Lambda^2 B = B* identify level 2 with the dual of level 1; tested: is the level-2 block of a '
              'one-variable middle letter the image of its own level-1 block under a fixed signed complement map, transposed or not?',
    result=res, conclusion='no: the supports do not correspond and the entrywise ratios are not constant. Reason: under the Hodge '
              'star a wedge with the column vector becomes an interior product, so the level-2 block of the letter for a column '
              'corresponds to the interior-product operator of the dual column, which is not a letter of the same monomial. '
              'No reduction of proof obligations is obtained from duality in v2.8.',
    reduction_count=0))

# ---- reachability / observability (support graph: exact; spans: rank at a rational point)
PT = {L.n: 3, L.W: sp.Rational(77, 10)}
mats = {typ: [{(a, b): Fraction(str(sp.Rational(ex(t).subs(PT)))) for a, b, t in r['entries']} for r in db['types'][typ]]
        for typ in ('first', 'mid', 'last')}


def rank(vecs):
    rows = [dict(v) for v in vecs if any(v.values())]
    piv = []
    basis = []
    for v in rows:
        v = dict(v)
        for p, b in zip(piv, basis):
            if v.get(p, 0):
                f = v[p] / b[p]
                for key, val in b.items():
                    v[key] = v.get(key, 0) - f * val
        v = {k_: x for k_, x in v.items() if x}
        if v:
            p = next(iter(sorted(v)))
            piv.append(p); basis.append(v)
    return len(basis), basis


def closure(start, ms, forward=True, allowed=None):
    """span of all vectors reachable from start under the matrices (row vectors x M, or columns M x)"""
    _, basis = rank([start])
    frontier = list(basis)
    while frontier:
        new = []
        for v in frontier:
            for M in ms:
                w = {}
                for (a, b), x in M.items():
                    src, dst = (a, b) if forward else (b, a)
                    if src in v and (allowed is None or dst in allowed):
                        w[dst] = w.get(dst, 0) + v[src] * x
                w = {k_: x for k_, x in w.items() if x}
                if w:
                    r0, _ = rank(basis)
                    r1, b1 = rank(basis + [w])
                    if r1 > r0:
                        basis = b1; new.append(w)
        frontier = new
    return basis


reach_all = closure({'001001': Fraction(1)}, mats['first'] + mats['mid'])
reach_conn = closure({'001001': Fraction(1)}, [M for M in mats['first'] + mats['mid']], allowed=set(LV[1] + LV[2] + ['001001']))
obs = closure({'111111': Fraction(1)}, mats['last'] + mats['mid'], forward=False)
dim_level = lambda basis, j: rank([{k_: x for k_, x in v.items() if lev(k_) == j} for v in basis])[0]
sup_all = sorted({k_ for v in reach_all for k_ in v})
dump('REACHABILITY_BY_LANGUAGE', dict(
    id='C4-REACH', status='exact support graph; spans: rank at n = 3, W = 77/10 (generic-rank evidence)',
    reachable_states_all_words=sup_all, dim_reachable_all=len(reach_all),
    dim_reachable_by_level={j: dim_level(reach_all, j) for j in range(4)},
    dim_reachable_connected=len(reach_conn), dim_reachable_connected_by_level={j: dim_level(reach_conn, j) for j in (1, 2)},
    dim_observable_from_final=len(obs), dim_observable_by_level={j: dim_level(obs, j) for j in range(4)},
    conclusion='all 20 states are reachable and observable; at the sample point the reachable and observable spans are full '
               'in each level, so no state-space quotient compatible with all letters exists at a generic point'))
dump('EXACT_QUOTIENT_CANDIDATES', dict(
    id='C4-QUOT', status='none found (v2.8)', note='a quotient must be invariant under all letters of the admissible language and keep the '
    'final evaluation; the spans above are full in levels 1 and 2 at a rational point, so a quotient of the level blocks needs a '
    'restriction of the language (e.g. the single-variable letters of one level, Lemma S61) - left to C8', candidates=[]))
print('blocks', dict(kinds)); print('reach', len(reach_all), 'connected', len(reach_conn), 'observable', len(obs))
