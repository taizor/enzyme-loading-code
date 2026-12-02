"""Independent verifier for the level structure of the vertex letters (Phase C2, v2.8: C6-1, Lemma S56).

    python3 review/verifiers/verify_levels.py

Reads research/TIER_LETTER_DATABASE.json (certified by verify_letter_algebra.py), lib/cones.py, lib/exact.py; nothing
under code/, no pickles, no floating point. The level of a state (k, p, u; z_k, z_p, pi) is k + p + u. Checks, for all
1,078 vertex letters:
  1. every provenance of a letter has the same number k of columns (a complex of power 2 counts twice), and every nonzero
     entry moves level s to level s + k - 1 (first tier: from (0,0,1; 0,0,1), level 1);
  2. lower block Lo = {level 0 = (0,0,0; 0,0,0), f = (0,0,1; 0,0,1)}: every nonzero entry into Lo comes from Lo, and these
     entries are strictly positive on n >= 1, W >= 2n - 1 (positive coefficients in n = a + 1, W = s + 2a + 1 and a
     positive constant term);
  3. upper block Up = {final = (1,1,1; 1,1,1), g = (1,1,0; 1,1,0)}: every nonzero entry out of Up goes to Up, and these
     entries are strictly positive (the letter without variables maps final to g with entry 1; g is reached from no
     other state of Up by the empty letter, and g -> g, g -> final, final -> final are the only other entries);
  4. the four states of Lo and Up have D = 1 (notes/TRANSFER_SIGN_GAUGE.md), so 2 and 3 hold in both sign conventions.
Consequences (proof): along a word, a path that ends in Lo at a cut stays in Lo before it (by 2, backwards), and a path
that starts in Up at a cut stays in Up after it (by 3); level 0 and level 3 have one state each, so a word at level 0 at an
internal cut is (positive prefix factor) x (the suffix entered at level 0), and a word at level 3 at an internal cut is
(prefix ending at the final state) x (positive suffix factor). The level-3 statement needs the state g, which the text
of Lemma S56 did not name (corrected in the manuscript, v2.8).
Writes review/out/ledger_levels.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
import cones as C

t00 = time.time()
db = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
lev = lambda b: int(b[0]) + int(b[1]) + int(b[2])
D = lambda b: (-1) ** ((lev(b) - 1) * (int(b[2]) + int(b[5])) % 2)
LO, UP = {'000000', '001001'}, {'111111', '110110'}
check(all(D(b) == 1 for b in LO | UP), 'D = 1 on the boundary blocks')
strict = lambda p: C.sign_on_domain(p) == 1 and C.const_term_on_domain(p) > 0
cnt = dict(entries=0, into_lo=0, out_of_up=0, empty_letters=0)
for typ in ('first', 'mid', 'last'):
    for r in db['types'][typ]:
        ks = {sum(int(p) for _, p in vl) for vl, ch in r['provenance']}
        check(len(ks) == 1, f'{r["id"]}: one column count')
        k = ks.pop()
        cnt['empty_letters'] += k == 0
        for a, b, t in r['entries']:
            p = C.from_terms(t)
            check(p != {}, f'{r["id"]}: stored entries are nonzero')
            check(lev(b) - lev(a) == k - 1, f'{r["id"]}: level {lev(a)} -> {lev(b)} with k = {k}')
            if typ == 'first':
                check(a == '001001', f'{r["id"]}: first-tier letters start at (0,0,1; 0,0,1)')
            if typ == 'last':
                check(b == '111111', f'{r["id"]}: last-tier letters end at the final state')
            if b in LO:
                check(a in LO and strict(p), f'{r["id"]}: entry {a} -> {b} into the lower block')
                cnt['into_lo'] += 1
            if a in UP:
                check(b in UP and strict(p), f'{r["id"]}: entry {a} -> {b} out of the upper block')
                cnt['out_of_up'] += 1
            cnt['entries'] += 1
check(cnt['empty_letters'] == 2, 'the letters without variables: one first-tier, one middle')
led = [dict(id='C6-LEVELS', status='INDEPENDENT_CERTIFICATE_VERIFIED',
            what=f'Lemma S56: level shift k - 1 on {cnt["entries"]} entries of 1,078 letters; {cnt["into_lo"]} entries into '
                 f'{{level 0, f}} and {cnt["out_of_up"]} out of {{final, (1,1,0;1,1,0)}}, all from/to the block and strictly positive')]
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_levels.json'), 'w'), indent=1)
print(f'levels: {cnt}')
print(f'VERIFIED ({time.time() - t00:.0f}s)')
