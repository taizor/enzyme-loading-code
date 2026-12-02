"""Independent verifier of the word-grammar coverage of the safe side of the two-enzyme law (Phase C2, v2.8: C6-3).

    python3 review/verifiers/verify_word_grammar.py

Reads research/TIER_LETTER_DATABASE.json (certified by verify_letter_algebra.py), lib/cones.py, lib/exact.py; nothing
under code/, no pickles, no floating point.

What is certified: a statement about words only (which proof class each word belongs to), not the nonnegativity of any word
value. The value statements are the cited propositions; Proposition S59 (sub-path monotonicity) is a separate obligation.

The alphabet is read from the database: a letter of type first / mid / last with an entry from level i to level j is a
symbol (type, i, j) (levels: k + p + u; Lemma S56, verify_levels.py). A closed path of length T >= 2 is a word
first mid^(T-2) last from level 1 (the initial state f) to level 3; an open-start path of length T >= 1 is mid^(T-1) last
from level 0 (its first tier has an upstream tier) to level 3. A cut is internal if it is not after the last letter.
Classes (the hypotheses of the cited statements, transcribed; T >= 4 where they say so):
  R0     some internal cut at level 0: Lemma S56 + Proposition S58 (a positive prefix factor times an open-start suffix)
  R3     some internal cut at level 3: Lemma S57 + Proposition S58 (a nonnegative combination of words of the prefix path);
         at the cut after a closed first tier the prefix is the first letter's entry f -> final, checked positive here
  S98    connected (every internal cut at level 1 or 2), at least one bounce (a middle letter from level 2 to level 1)
  S137   closed, connected, T >= 4, no rise and no bounce (all internal cuts at level 1)
  S139   closed, connected, T >= 4, the first letter rises (level 1 -> 2), no bounce
  S135   closed, connected, T >= 4, no bounce, one rise at a middle tier j with 1 <= j <= L - 3 (with S121-S124, S125)
  S91/92 closed, connected, T >= 4, no bounce, the rise at tier L - 2 (with S90)
  S88    closed, connected, T >= 4, no bounce, the rise at tier L - 1
  S140   open, connected, the first letter has three variables (level 0 -> 2), T >= 2, no bounce (S98 otherwise)
  S149   open, connected, the first letter has two variables (level 0 -> 1), T >= 2
  S150   connected closed words with T = 2, 3; connected open words with T = 2, 3; open words with T = 1 (last letter
         from level 0)
The check: the product of the word automaton (states: start type, level, length capped at 4, bounce seen, rise tier
relative to the start (0, or >= 1) and number of letters after it (capped at 3), internal cut at level 0 or 3 seen) with
the class predicates; a breadth-first search over its finitely many states visits every word of every length, and every
accepting state must satisfy at least one class. This is the emptiness of L minus the union of the class languages.
Writes review/out/ledger_grammar.json and review/out/word_grammar.json (copied to research/WORD_GRAMMAR.json by
generators/gen_v28_c7c8.py).
"""
import json, os, sys, time
from collections import deque
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
import cones as C

t00 = time.time()
db = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
lev = lambda b: int(b[0]) + int(b[1]) + int(b[2])
SYM = {typ: sorted({(lev(a), lev(b)) for r in db['types'][typ] for a, b, t in r['entries']}) for typ in ('first', 'mid', 'last')}
check(all(i == 1 for i, j in SYM['first']) and all(j == 3 for i, j in SYM['last']), 'first letters from f, last letters into final')
# the first letters' entries f -> final (used by R3 at the cut after a closed first tier)
fin = [C.from_terms(t) for r in db['types']['first'] for a, b, t in r['entries'] if a == '001001' and b == '111111']
check(fin and all(C.sign_on_domain(p) == 1 and C.const_term_on_domain(p) > 0 for p in fin), 'first-tier entries f -> final positive')


def classes(st, T_cap):
    start, level, n, bounce, rise, red0, red3, first_k = st
    out = []
    if red0:
        out.append('R0')
    if red3:
        out.append('R3')
    conn = not red0 and not red3
    if not conn:
        return out
    if bounce:
        out.append('S98')
    if start == 'closed':
        if n in (2, 3):
            out.append('S150')
        if n >= 4 and not bounce:
            if rise is None:
                out.append('S137')
            else:
                r0, after = rise                     # after = L - r, capped at 3
                if r0:
                    out.append('S139')
                if not r0 and after >= 3:
                    out.append('S135')
                if after == 2:
                    out.append('S91/92')
                if after == 1:
                    out.append('S88')
    else:
        if n == 1 or (n in (2, 3) and first_k in (2, 3)):
            out.append('S150')
        if n >= 2 and first_k == 3 and not bounce:
            out.append('S140')
        if n >= 2 and first_k == 2:
            out.append('S149')
    return out


init = [('closed', 1, 0, False, None, False, False, None), ('open', 0, 0, False, None, False, False, None)]
seen = set(); acc = {}; q = deque(init)
while q:
    st = q.popleft()
    if st in seen:
        continue
    seen.add(st)
    start, level, n, bounce, rise, red0, red3, first_k = st
    first = n == 0
    types = (['first'] if start == 'closed' else ['mid']) if first else ['mid']
    for typ in types + ['last']:
        if typ == 'last' and first and start == 'closed':
            continue                                  # a closed path has T >= 2
        for i, j in SYM[typ]:
            if i != level:
                continue
            k = j - i + 1
            nb = bounce or (typ == 'mid' and i == 2 and j == 1 and not first)
            nr = rise
            if rise is not None:
                nr = (rise[0], min(rise[1] + 1, 3))
            if typ in ('first', 'mid') and i == 1 and j == 2:
                nr = (first, 0) if rise is None else ('second', 0)
            fk = k if first else first_k
            n2 = min(n + 1, 4)
            if typ == 'last':
                fin_st = (start, j, n2, nb, nr, red0, red3, fk)
                acc.setdefault(fin_st, set()).add((typ, i, j))
            else:
                new = (start, j, n2, nb, nr, red0 or j == 0, red3 or j == 3, fk)
                if new[4] is not None and new[4][0] == 'second':
                    check(nb, 'a second rise needs a bounce in between')
                q.append(new)
unc = [s for s in acc if not classes(s, 4)]
check(not unc, f'uncovered word classes: {unc[:5]}')
cover = {}
for s in acc:
    for c in classes(s, 4):
        cover[c] = cover.get(c, 0) + 1
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
check(set(cover) == {'R0', 'R3', 'S98', 'S137', 'S139', 'S135', 'S91/92', 'S88', 'S140', 'S149', 'S150'}, 'every class is used')
json.dump(dict(version='v2.8', id='C6-GRAMMAR', status='exact (finite automaton, all lengths)', alphabet={k: v for k, v in SYM.items()},
               automaton_states=len(seen), accepting_states=len(acc), classes_used=cover,
               note='coverage of words by proof classes only; the values are the cited statements; Proposition S59 separate'),
          open(os.path.join(R_, 'out', 'word_grammar.json'), 'w'), indent=1)
led = [dict(id='C6-COVERAGE', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
            what=f'every word of every closed or open-start path lies in a proof class ({len(seen)} automaton states, '
                 f'{len(acc)} accepting); word coverage only')]
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_grammar.json'), 'w'), indent=1)
print(f'grammar: {len(seen)} states, {len(acc)} accepting, classes {cover}')
print(f'VERIFIED ({time.time() - t00:.0f}s)')
