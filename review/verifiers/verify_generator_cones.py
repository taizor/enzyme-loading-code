"""Independent verifier for the generator cones of the vertex letters (Phase C2, v2.8: C3D; Lemma S55, cone part).

    python3 review/verifiers/verify_generator_cones.py [--only first,mid,last]

Reads research/TIER_LETTER_DATABASE.json (certified by verify_letter_algebra.py), certificates/generator_cones.json,
lib/cones.py and lib/exact.py; nothing under code/, no pickles, no floating point.

For each tier type: the generator list is a set of database IDs; the certificates cover exactly the other letters; every
certificate V = sum_i (num_i / den) G_i uses generators only and satisfies den * V = sum_i num_i * G_i entrywise as integer
polynomials in (W, n); with n = a + 1, W = s + 2a + 1, den has single-signed coefficients and a nonzero constant term, and
every num_i has coefficients of the sign of den. Hence on the whole domain n >= 1, W >= 2n - 1 (boundaries n = 1 and
W = 2n - 1 included) every vertex letter is a nonnegative combination of the generators, and the cone of the 1,078 vertex
letters equals the cone of the generators. (Extremality of each generator is not claimed here: it is the floating-point
LP evidence of gen_v28_cones.py.)
Writes review/out/ledger_cones.json unless --only is given.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
import cones as C

ONLY = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else None
TYPES = ONLY or ['first', 'mid', 'last']
EXPECT = {'first': (79, 33), 'mid': (728, 282), 'last': (271, 77)}
t00 = time.time()
db = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
cf = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
led = []
stats = {}
for typ in TYPES:
    rows = db['types'][typ]
    let = {r['id']: {(e[0], e[1]): C.from_terms(e[2]) for e in r['entries']} for r in rows}
    T = cf['types'][typ]
    gens = T['generators']; certs = T['certificates']
    check(len(set(gens)) == len(gens) and set(gens) <= set(let), f'{typ}: generators are database letters')
    check(set(certs) == set(let) - set(gens), f'{typ}: certificates cover exactly the non-generators')
    check((len(let), len(gens)) == EXPECT[typ], f'{typ}: {EXPECT[typ][0]} letters, {EXPECT[typ][1]} generators')
    nsup = 0
    for vid, c in certs.items():
        sup = c['support']
        check(len(sup) == len(c['num']) and len(set(sup)) == len(sup) and set(sup) <= set(gens), f'{typ} {vid}: support of generators')
        den = C.from_terms(c['den']); nums = [C.from_terms(t) for t in c['num']]
        sd = C.sign_on_domain(den)
        check(sd != 0 and C.const_term_on_domain(den) != 0, f'{typ} {vid}: denominator single-signed, nonzero on the domain')
        check(all(C.sign_on_domain(p) == sd for p in nums), f'{typ} {vid}: coefficients nonnegative on the domain')
        keys = set(let[vid]).union(*[set(let[g]) for g in sup])
        for k in keys:
            lhs = C.mul(den, let[vid].get(k, {}))
            rhs = {}
            for g, p in zip(sup, nums):
                rhs = C.add(rhs, C.mul(p, let[g].get(k, {})))
            check(C.add(lhs, rhs, -1) == {}, f'{typ} {vid}: den * V = sum num_i G_i at entry {k}')
        nsup += len(sup)
    stats[typ] = (len(gens), len(certs), nsup)
    print(f'{typ}: {len(gens)} generators, {len(certs)} exact certificates ({nsup} support terms) ({time.time() - t00:.0f}s)', flush=True)

if ONLY is None:
    tg = sum(v[0] for v in stats.values()); tc = sum(v[1] for v in stats.values())
    check((tg, tc) == (392, 686), '392 generators, 686 certificates')
    led += [dict(id='C3D-CONE', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                 what=f'cone of the 1,078 vertex letters = cone of {tg} generators on n >= 1, W >= 2n - 1: {tc} exact certificates')]
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_cones.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
else:
    print(f'PARTIAL CHECK PASSED for {ONLY} (not a verification: no ledger written)')
