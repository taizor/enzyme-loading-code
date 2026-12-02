"""Independent verifier for the open end (Phase C2, v2.8: C6-2, Lemma S57).

    python3 review/verifiers/verify_prefix_end.py

Reads research/TIER_LETTER_DATABASE.json (certified by verify_letter_algebra.py), certificates/prefix_end.json,
lib/cones.py, lib/exact.py; nothing under code/, no pickles, no floating point.

Checks: the middle letters with a nonzero column into the final state are exactly the certified ones (727; the only other
middle letter is the letter without variables, which has no entry into the final state); every certificate expresses the
column as sum_i (num_i / den) times columns into the final state of last letters, exactly (den * column = sum num_i *
column_i entrywise, integer polynomials in W, n), with den single-signed and nonzero and every num_i of its sign on
n >= 1, W >= 2n - 1 (n = a + 1, W = s + 2a + 1).
Consequence (proof, with Lemma S56 as certified by verify_levels.py): a word at level 3 at an internal cut t has value
(prefix up to t, ending at the final state) x (positive suffix factor); replacing the letter of tier t by the combination
of last letters writes the prefix value as a nonnegative combination of words of the path on the tiers up to t, entered
as the full path is (closed, or open-start); the start is not touched.
Writes review/out/ledger_prefix.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
import cones as C

t00 = time.time()
db = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
cf = json.load(open(os.path.join(R_, 'certificates', 'prefix_end.json')))
FIN = '111111'
col = lambda r: {a: C.from_terms(t) for a, b, t in r['entries'] if b == FIN}
mid = {r['id']: col(r) for r in db['types']['mid']}
last = {r['id']: col(r) for r in db['types']['last']}
with_col = {k for k, v in mid.items() if v}
check(set(cf['certificates']) == with_col and len(with_col) == 727, '727 middle columns into the final state, all certified')
check(set(cf['without_column']) == set(mid) - with_col == {k for k, r in zip(mid, db['types']['mid'])
                                                           if all(sum(int(p) for _, p in vl) == 0 for vl, ch in r['provenance'])},
      'the only middle letter without a column into the final state is the letter without variables')
nsup = 0
for vid, c in cf['certificates'].items():
    sup = c['support']
    check(len(sup) == len(c['num']) and len(set(sup)) == len(sup) and set(sup) <= set(last), f'{vid}: support of last letters')
    den = C.from_terms(c['den']); nums = [C.from_terms(t) for t in c['num']]
    sd = C.sign_on_domain(den)
    check(sd != 0 and C.const_term_on_domain(den) != 0, f'{vid}: denominator single-signed and nonzero on the domain')
    check(all(C.sign_on_domain(p) == sd for p in nums), f'{vid}: coefficients nonnegative on the domain')
    for s in set(mid[vid]).union(*[set(last[g]) for g in sup]):
        rhs = {}
        for g, p in zip(sup, nums):
            rhs = C.add(rhs, C.mul(p, last[g].get(s, {})))
        check(C.add(C.mul(den, mid[vid].get(s, {})), rhs, -1) == {}, f'{vid}: column identity at incoming state {s}')
    nsup += len(sup)
led = [dict(id='C6-PREFIX', status='INDEPENDENT_CERTIFICATE_VERIFIED',
            what=f'Lemma S57: 727 middle columns into the final state = nonnegative combinations of last columns ({nsup} terms), exact')]
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_prefix.json'), 'w'), indent=1)
print(f'prefix end: 727 certificates, {nsup} support terms')
print(f'VERIFIED ({time.time() - t00:.0f}s)')
