"""v2.8 data for C6-3, C7 and C8 (research/): WORD_GRAMMAR (copied from the verifier output), CRITICAL_WORDS, CRITICAL_FACES,
INVARIANT_CONE_CANDIDATES, P143_COMMON_PRIMITIVES, and additions to FAILED_REDUCTIONS.

    python3 review/verifiers/verify_word_grammar.py && python3 review/generators/gen_v28_c7c8.py
Status words: proved, exact-finite, exploratory, not started.
"""
import json, os, sys
from collections import defaultdict
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import cones as C

rd = os.path.join(R_, 'research')
dump = lambda name, obj: json.dump(obj, open(os.path.join(rd, name + '.json'), 'w'), indent=1)
wg = json.load(open(os.path.join(R_, 'out', 'word_grammar.json')))
wg['later_use'] = 'connects Lemmas S56, S57 and Propositions S58, S59 to the proof classes of Section S3; the value statements stay with them'
dump('WORD_GRAMMAR', wg)
db = json.load(open(os.path.join(rd, 'TIER_LETTER_DATABASE.json')))
lev = lambda b: int(b[0]) + int(b[1]) + int(b[2])

# C8: is there a diagonal sign gauge making the single-variable level blocks entrywise nonnegative on the domain?
gauge = {}
for L_ in (1, 2):
    sg = defaultdict(set)
    for r in db['types']['mid']:
        if sum(int(p) for _, p in r['provenance'][0][0]) != 1:
            continue
        for a, b, t in r['entries']:
            if lev(a) == L_:
                sg[(a, b)].add(C.sign_on_domain(C.from_terms(t)))
    mixed = sorted(f'{a}->{b}' for (a, b), v in sg.items() if len(v) > 1 or 0 in v)
    gauge[f'level {L_}'] = dict(entries=len(sg), entries_of_both_signs_or_indefinite=len(mixed), examples=mixed[:6])
dump('INVARIANT_CONE_CANDIDATES', dict(
    id='C8-CONES', status='exploratory (v2.8 preliminaries)',
    definition='a closed convex cone K in a level block (V_1 or V_2, 9-dimensional) with M K in K for every single-variable '
               'letter M of that level and the final evaluation nonnegative on K',
    orthant_test=dict(result='negative', detail=gauge, conclusion='no diagonal sign gauge makes the single-variable blocks '
                      'nonnegative: some entries change sign between letters or on the domain, so the orthant (in any sign '
                      'gauge) is not invariant'),
    candidates=[dict(name='support-function cone of the U ratios (Lemma S64, the polygons H_t)', status='not started',
                     note='the paper\'s decoupled criterion (C1)-(C3) is a cone condition of this kind at one cut; to be '
                          'tested as an invariant family in v2.9')]))
dump('CRITICAL_WORDS', dict(
    id='C7-CRITWORDS', status='not started (v2.8: definition fixed)',
    definition='a word of generator letters whose value vanishes at W = W* for some sizes (tight words); the canonical words '
               'of Theorem S53 are tight for their form', known='Theorem S53 (canonical words), Section S3.5 (canonical tails)',
    plan='enumerate with the letter database and the grammar classes; compare with the canonical words'))
dump('CRITICAL_FACES', dict(
    id='C7-CRITFACES', status='not started (v2.8: definition fixed)',
    definition='faces of the generator cones (C3D) that contain the letters of critical words'))
dump('P143_COMMON_PRIMITIVES', dict(
    id='C7-P143', status='specification (v2.8), no long run started',
    targets=['P143 / Proposition S121', 'P144 / Proposition S122', 'P145 / Proposition S123', 'P146 series / Proposition S124'],
    first_items=['gen: the generator letters used by the core (C3D database IDs)', 'j1n1, j1n2: the rise tier j = 1 with n_1 = 1, 2'],
    common_primitives_to_extract=['coefficient tests in a = n - 1, s = W - (2n - 1) (lib/cones.py)', 'the box slack of Lemma S78',
                                  'the support function h_t (Lemma S64)', 'exact certificates in the JSON format of '
                                  'certificates/generator_cones.json'],
    verification_spec='each case: ID, expected set, split, checkpoint, restart condition, maximal memory, fixed before running; '
                      'no long run in v2.8',
    dependencies=['C3D-CONE', 'C6-COVERAGE']))
fr = os.path.join(rd, 'FAILED_REDUCTIONS.json')
old = json.load(open(fr))
add = [dict(id='v2.8-DUAL', what='exterior duality Lambda^2 = dual of level 1 as a fixed signed complement map on the letters',
            result='fails (research/EXTERIOR_DUALITY.json): supports and ratios do not correspond', obstruction='the Hodge star turns the '
            'wedge with a column into an interior product, not a letter'),
       dict(id='v2.8-ORTHANT', what='a sign-gauged orthant as an invariant cone of the single-variable level blocks',
            result='fails (research/INVARIANT_CONE_CANDIDATES.json)'),
       dict(id='v2.8-S53FACTOR', what='the t-dependent factor (-1)^((t-1)(a\'-a)-a\') as the letter-wise relation of Theorem S53 to Lemma S52',
            result='incorrect letter by letter; the relation is the t-free gauge D (notes/TRANSFER_SIGN_GAUGE.md); conclusion for words unaffected'),
       dict(id='v2.8-QUOTIENT', what='a state-space quotient compatible with all letters', result='none: the reachable and observable spans are '
            'full in levels 1 and 2 at a rational point (research/REACHABILITY_BY_LANGUAGE.json)')]
if isinstance(old, dict):
    old.setdefault('v2.8', add)
else:
    old = [x for x in old if not str(x.get('id', '')).startswith('v2.8-')] + add
json.dump(old, open(fr, 'w'), indent=1)
print('written')
