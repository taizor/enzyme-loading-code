"""v2.7 priority-7 data (research/): ROOT_POLYTOPE_LEMMA, EXTERIOR_TRANSFER_THEOREM, TRANSFER_STATE_DEFINITIONS,
TRANSFER_BASIS_MAPS, TRANSFER_SIGN_IDENTITIES, STATE_REACHABILITY, PARITY_AND_DUALITY, DOMAIN_INEQUALITIES,
DIRECTIONAL_THRESHOLDS_STATUS, PHASE_C_DATA_STATUS; additions to CRITICAL_EQUALITIES and FAILED_REDUCTIONS.

    python3 review/generators/gen_v27_data.py
Status words: proved (a written proof), exact-finite (an exact check of finitely many cases), exploratory, not started.
"""
import itertools, json, os, sys
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from transfer import theorem25, ring_rows, transfer_F, states
from compose import ring, names_of
rd = os.path.join(R_, 'research')
W = lambda name, obj: json.dump(obj, open(os.path.join(rd, name + '.json'), 'w'), indent=1)

W('ROOT_POLYTOPE_LEMMA', dict(status='proved', note='notes/ROOT_POLYTOPE_LEMMA.md',
  statement='closure of the realizable q of a step with m routes (q = v for kinases, -v for phosphatases) = {sum q = 0, sum |q| <= 2} = conv{e_i - e_j}',
  vertices={str(m): m * (m - 1) for m in range(2, 6)}, checked='exact-finite: m = 2..5 unrestricted, m = 2..4 all 114 sign patterns'))
W('EXTERIOR_TRANSFER_THEOREM', dict(status='proved (general T); exact-finite regression T = 2..6', note='notes/EXTERIOR_TRANSFER_THEOREM.md',
  statement='det(L X R~) of a Theorem 25 network in ring coordinates = <top| T_L ... T_0 |1>, T_t(eta (x) xi) = sum over column subsets of '
            'iota_{U_(t-1)*}(eta ^ lambda...) (x) iota_{P_(t-1)*}(xi ^ rho...) times the terms; state space sum_j Lambda^j A (x) Lambda^j B, dim 20'))
W('TRANSFER_STATE_DEFINITIONS', dict(status='proved', order='by degree j, then lexicographic in (U, K, P) and (Pt, zK, zP)',
  states=[dict(id=i, degree=len(a), laws=list(a), rows=list(b),
               lemma_S52_bits=dict(k=int('K' in a), p=int('P' in a), u=int('U' in a), z_k=int('zK' in b), z_p=int('zP' in b), pi=int('Pt' in b)))
          for i, (a, b) in enumerate(states())],
  initial='degree 0 (ours); Lemma S52: (0,0,1; 0,0,1) = a virtual U_(-1), P_(-1) contracted at tier 0', final='(U, K, P) x (Q, zK, zP)'))
maps = []
for ns in [(1, 1), (2, 1), (1, 1, 1), (2, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1)]:
    net = theorem25(list(ns)); ln, rn, Lr, Rr, eps = ring_rows(net, list(ns))
    maps.append(dict(sizes=list(ns), law_order=ln, row_order=rn, eps=int(eps), local='every species local to its tier (checked)'))
W('TRANSFER_BASIS_MAPS', dict(status='exact-finite for the listed sizes; the triangular structure is proved for all T',
  change='P_t = kernel row of the top form of tier t = first form of tier t + combination of earlier coordinates (unit triangular)', cases=maps))
W('TRANSFER_SIGN_IDENTITIES', dict(status='proved (merge signs); relation to Theorem S53 local sign: not started',
  rules=['wedging e_i into a sorted key costs (-1)^(number of elements of the key larger than i)',
         'contraction of U_(t-1) (P_(t-1)) removes the leading element of the key: no sign, because the global order puts it first',
         'gauge: counting the elements smaller than i instead, on both the law and the row side, multiplies each term by (-1)^(2 deg) = 1 (equal degrees); a change on one side only is detected (tests/test_phaseC.py)']))
reach = []
for ns in [(1, 1, 1), (2, 1, 1), (1, 2, 1)]:
    net = theorem25(list(ns)); ctx = ring(names_of(net) + ['W']); tr = []
    transfer_F(net, list(ns), ctx, True, trace=tr)
    reach.append(dict(sizes=list(ns), supports_after_tier=[[dict(laws=list(a), rows=list(b)) for a, b in sup] for sup in tr],
                      counts=[len(sup) for sup in tr]))
W('STATE_REACHABILITY', dict(status='exact-finite (symbolic in all variables, sizes listed); general statement not proved',
  note='support of the state after each tier with all parameters symbolic: a state absent here is unreachable for these sizes',
  cases=reach))
W('PARITY_AND_DUALITY', dict(status='definition only; whether the tier operators commute with it: not started',
  complement='Lambda^j A (x) Lambda^j B -> Lambda^(3-j) A (x) Lambda^(3-j) B, (S, R) -> (complement of S, complement of R) with sign '
             '(-1)^(sum of positions of S) * (-1)^(sum of positions of R) (Hodge star in the ordered local bases), exchanging the 9 states of '
             'degree 1 and the 9 of degree 2', questions=['relation to level 1 / level 2 and to the three blocks of Theorem S53',
                                                         'parity dependence of the signs along a word']))
W('DOMAIN_INEQUALITIES', dict(status='proved', note='notes/DOMAIN_LEMMA.md',
  identities=['Bj1x bound = beta_(j+1)', 'BL1x bound = beta_(L-1)', 'B0x bound = beta_0 (archive check only)',
              'beta_i - delta_i = n_i M_i n_L (Pi_i + d_i) + S_i - M_i + 1 >= n_i n_L > 0', '|d_i| <= Pi_i - 1', 'S_i >= M_i - 1',
              'Q_i(beta_i) = delta_i - beta_i < 0, hence W_i + 1 > beta_i'],
  equality='none: all domain conditions hold strictly for W >= W*'))
W('DIRECTIONAL_THRESHOLDS_STATUS', dict(status='research data, frozen (v2.6); not claims of the paper',
  values={'0 reversed upstream steps': '4', '1': '3', '2': '(3 + sqrt 33)/2', '3': '3 + sqrt 19'},
  meaning=['(1) exact thresholds of the vertex coefficient test: established (exact brackets and factors, FLUX_DIRECTION_DOMAINS)',
           '(2) a sufficient condition for the stable sign at steady states with those flux directions: yes, at and above these values',
           '(3) sharp safety thresholds of the network per direction: NOT established; a negative coefficient is not a wrong-sign '
           'steady state; sharpness would need a realization (as for Corollary 26) or a dominance argument']))
st = json.load(open(os.path.join(rd, 'CRITICAL_EQUALITIES.json')))
st['corollary26_cascade'] = dict(kind='leading coefficient along an explicit family', value='(W - 7)/2', zero='W = 7 (exactly the threshold)')
st['domain_lemma'] = dict(kind='strict inequality', value='W_i + 1 > beta_i', zero='never (Q_i(beta_i) = delta_i - beta_i < 0)')
json.dump(st, open(os.path.join(rd, 'CRITICAL_EQUALITIES.json'), 'w'), indent=1, sort_keys=True)
fr = json.load(open(os.path.join(rd, 'FAILED_REDUCTIONS.json')))
fr.setdefault('v2.7', [
    dict(what='symbolic direct determinant of Theorem 25 networks at T = 4', reason='exceeds the memory of this machine; the transfer '
         'needs 0.1 s per point, so the regression at T = 4..6 is at parameter points'),
    dict(what='the full Theorem 25 network with W symbolic in F (MAPK cascade, k = 6)', reason='memory; the loading substitution is '
         'applied after the determinant instead (mapkcomp.leading_coefficient)')])
json.dump(fr, open(os.path.join(rd, 'FAILED_REDUCTIONS.json'), 'w'), indent=1)
W('PHASE_C_DATA_STATUS', dict(items={
    'ROOT_POLYTOPE_LEMMA': 'proved', 'EXTERIOR_TRANSFER_THEOREM': 'proved; regression T = 2..6', 'TRANSFER_STATE_DEFINITIONS': 'proved',
    'TRANSFER_BASIS_MAPS': 'exact-finite (structure proved)', 'TRANSFER_SIGN_IDENTITIES': 'proved in part (S53 local sign: not started)',
    'STATE_REACHABILITY': 'exact-finite (small sizes)', 'STATE_OBSERVABILITY': 'not started', 'EXACT_QUOTIENT_CANDIDATES': 'not started',
    'TIER_LETTER_DATABASE': 'not started (the operators exist in lib/transfer.py; letters of Lemma S55 not yet extracted)',
    'GENERATOR_CONE_CERTIFICATES': 'not started', 'WORD_GRAMMAR': 'not started', 'PARITY_AND_DUALITY': 'definition only',
    'DOMAIN_INEQUALITIES': 'proved', 'SHARED_PROOF_PRIMITIVES': 'survey only (PHASE_C_SURVEY.json, v2.6)',
    'CRITICAL_EQUALITIES': 'extended', 'FAILED_REDUCTIONS': 'extended', 'INVARIANT_CONE_CANDIDATES': 'not started'}))
print('written')
