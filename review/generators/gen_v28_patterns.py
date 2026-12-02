"""v2.8 (C3D-4, C6-2) summaries: GENERATOR_CONE_CERTIFICATES, CONE_COEFFICIENT_PATTERNS, PREFIX_END_CERTIFICATES (research/),
and the comparison of the generator rays with the archived ksp_tgens_*.pkl (optional argument: the folder holding them;
a data statement, not part of any verifier).

    python3 review/generators/gen_v28_patterns.py [folder of the archived ksp_tgens_*.pkl]
"""
import json, os, pickle, sys
from collections import Counter
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import numpy as np, sympy as sp
import letters as L
import cones as C

rd = os.path.join(R_, 'research')
dump = lambda name, obj: json.dump(obj, open(os.path.join(rd, name + '.json'), 'w'), indent=1)
db = json.load(open(os.path.join(rd, 'TIER_LETTER_DATABASE.json')))
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
pe = json.load(open(os.path.join(R_, 'certificates', 'prefix_end.json')))
OLD = sys.argv[1] if len(sys.argv) > 1 else '/tmp/old/code'
SI = {L.sbits(s): i for i, s in enumerate(L.STATES)}


def expr(tl):
    return L.terms_expr(tl)


def pattern(certs):
    sup = Counter(len(c['support']) for c in certs.values())
    dens = Counter(str(sp.factor(expr(c['den']))) for c in certs.values())
    const = sum(1 for c in certs.values() if all(x == 0 and y == 0 for t in c['num'] + [c['den']] for x, y, _ in t))
    return dict(support_sizes=dict(sorted(sup.items())), distinct_denominators=len(dens), denominators=dens.most_common(12),
                parameter_free=const)


def rays(typ, nv_W=((1, 1), (2, 3.2), (3, 40), (7, 13.3))):
    rows = db['types'][typ]
    X = []
    for nv, Wv in nv_W:
        V = np.zeros((len(rows), 400))
        for k, r in enumerate(rows):
            for a, b, t in r['entries']:
                V[k, SI[a] * 20 + SI[b]] = sum(c * Wv ** x * nv ** y for x, y, c in t)
        X.append(V / np.linalg.norm(V, axis=1)[:, None])
    X = np.hstack(X); groups = []
    for k in range(len(rows)):
        for g in groups:
            if np.abs(X[g[0]] - X[k]).max() < 1e-10:
                g.append(k); break
        else:
            groups.append([k])
    return groups


summ = dict(version='v2.8', id='C3D-CONE', status='exact certificates, verified by verify_generator_cones.py',
            domain='n >= 1, W >= 2n - 1 (n = a + 1, W = s + 2a + 1; boundaries a = 0, s = 0 included)',
            dependencies=['TIER_LETTER_DATABASE', 'C3A-HULL'], later_use='Lemma S55 (safe side reduced to words of generators)', types={})
pat = dict(version='v2.8', id='C3D-PATTERNS', status='exact data (summaries of the certificates)', types={})
for typ in ('first', 'mid', 'last'):
    T = gc['types'][typ]
    g = rays(typ)
    gens = set(T['generators']); ids = [r['id'] for r in db['types'][typ]]
    ray_of = {ids[k]: i for i, grp in enumerate(g) for k in grp}
    gen_rays = {ray_of[x] for x in gens}
    entry = dict(letters=len(ids), generators=len(gens), certificates=len(T['certificates']), rays_at_sample_points=len(g),
                 generator_rays=len(gen_rays), generators_sharing_a_ray=len(gens) - len(gen_rays))
    old = os.path.join(OLD, f'ksp_tgens_{typ}.pkl')
    if os.path.exists(old):
        oldg = set(pickle.load(open(old, 'rb')))
        old_ids = {r['id'] for r in db['types'][typ] if r['old_id'] in oldg}
        entry['archived_generators'] = dict(count=len(old_ids), same_ids=len(old_ids & gens),
                                            same_rays={ray_of[x] for x in old_ids} == gen_rays)
    summ['types'][typ] = entry
    pat['types'][typ] = pattern(T['certificates'])
    # proportional letters: non-generators certified by one generator
    pat['types'][typ]['single_generator_multiples'] = sum(1 for c in T['certificates'].values() if len(c['support']) == 1)
pat['prefix_end'] = pattern(pe['certificates'])
pat['observations'] = ['every certificate uses a single support valid on the whole domain (no piecewise certificate was needed)',
                       'generator minimality is floating-point LP evidence at 17 sample points only']
dump('GENERATOR_CONE_CERTIFICATES', summ)
dump('CONE_COEFFICIENT_PATTERNS', pat)
dump('PREFIX_END_CERTIFICATES', dict(version='v2.8', id='C6-PREFIX', status='exact certificates, verified by verify_prefix_end.py',
     statement=pe['statement'], count=len(pe['certificates']), without_column=pe['without_column'],
     support_within_last_generators=sum(set(c['support']) <= set(gc['types']['last']['generators']) for c in pe['certificates'].values()),
     dependencies=['TIER_LETTER_DATABASE', 'C6-LEVELS'], later_use='Proposition S58 (level-3 reduction), open start and closed start alike'))
print(json.dumps(summ['types'], indent=0)); print(json.dumps({k: (v['support_sizes'], v['distinct_denominators'], v['parameter_free']) for k, v in pat['types'].items()}))
