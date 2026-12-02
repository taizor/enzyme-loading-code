"""v2.8 (C6-2, Lemma S57) data: every middle letter's column into the final state as a nonnegative combination of last
letters' columns into the final state, with exact certificates.

    python3 review/generators/gen_v28_prefix.py

Search (scipy, floating point) and exact solution as in gen_v28_cones.py, with the columns into the final state (20
entries, indexed by the incoming state) in place of the letters; the pool is the 77 last-tier generators, then all 271 last
letters. Writes certificates/prefix_end.json (read by verifiers/verify_prefix_end.py) and research/PREFIX_END_CERTIFICATES.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'generators'))
from gen_v28_cones import DB, SI, lp_support, exact_solve, single_sign, certificate, L
FIN = '111111'
t0 = time.time()
gens = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))['types']['last']['generators']
last = DB['types']['last']; mid = DB['types']['mid']
col = lambda r: [(SI[a], t) for a, b, t in r['entries'] if b == FIN]
ent = [col(r) for r in last] + [col(r) for r in mid]
nl = len(last)
pool1 = [i for i, r in enumerate(last) if r['id'] in set(gens)]
pool2 = list(range(nl))
certs = {}; empty = []
for j, r in enumerate(mid):
    k = nl + j
    if not ent[k]:
        empty.append(r['id']); continue
    for pool in (pool1, pool2):
        done = False
        for S in lp_support(pool, k, ent):
            c = exact_solve(S, k, ent)
            if c is None or any(single_sign(x) != 1 for x in c):
                continue
            den, nums = certificate(c)
            certs[r['id']] = dict(support=[last[i]['id'] for i in S], den=L.poly_terms(den), num=[L.poly_terms(x) for x in nums])
            done = True; break
        if done:
            break
    else:
        print('NO CERTIFICATE', r['id'], flush=True)
out = dict(version='v2.8', statement='Lemma S57: column into the final state of every middle letter = sum_i (num_i/den) * column into the final '
           'state of last letter i; num_i/den >= 0 on n >= 1, W >= 2n - 1', convention='ours (= Lemma S52); D(final) = 1, and the '
           'relation holds in the Theorem S53 convention as well (both sides multiplied by D(s_in) entrywise)',
           without_column=empty, certificates=certs)
json.dump(out, open(os.path.join(R_, 'certificates', 'prefix_end.json'), 'w'), indent=1)
print(f'{len(certs)} certificates; {len(empty)} middle letters without a column into the final state {empty}; '
      f'support pool: {sum(set(c["support"]) <= set(gens) for c in certs.values())} within the 77 generators ({time.time() - t0:.0f}s)')
