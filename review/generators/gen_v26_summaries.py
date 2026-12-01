"""v2.6 (B8, B11-4, C0, priority-7 data): GENERAL_KERNEL_LEMMA, FLUX_DIRECTION_DOMAINS, ALGEBRAIC_THRESHOLDS,
MINIMAL_REALIZATION_CANDIDATES, FAILED_GENERALIZATIONS, TRANSFER_KERNEL_CONNECTION (research/).

    python3 review/generators/gen_v26_summaries.py   (after gen_shared_certificates.py)
The thresholds per flux-direction class are bracketed exactly (the vertex test passes at the upper rational bracket and
fails at the lower one) and identified with the factor that vanishes there; this is research data beyond the paper.
"""
import json, os, sys
from fractions import Fraction as Fr
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import numpy as np
import sympy as sp
from shared import network, F_W, coefficient_table, patterns, box_vertices, certify_plan, values_in_W
from compose import ring, names_of
from qsqrt import QS
rd = os.path.join(R_, 'research')
Wsym = sp.Symbol('W')

N = network('sharedP31'); ctx = ring(names_of(N) + ['W'])
tab, pn, cn = coefficient_table(N, F_W(N, ctx), ctx)
up = [i for i, st in enumerate(N.steps) if st[0] == 'A']
classes = {}
for p in patterns(N):
    classes.setdefault(sum(1 for i in up if p[i] == -1), []).append(p)
brackets = {0: (Fr(3999, 1000), Fr(4)), 1: (Fr(2999, 1000), Fr(3)), 2: (Fr(43722, 10000), Fr(43723, 10000)),
            3: (Fr(73588, 10000), Fr(73589, 10000))}
allv = sorted({v for p in patterns(N) for v in box_vertices(N, p)})
vals, pts, keys = values_in_W(N, tab, allv)
na = len(N.cpl)
col = {}
for j, q in enumerate(pts):
    col.setdefault(q[:len(q) - na], []).append(j)
out = []
for nrev, pats in sorted(classes.items()):
    lo, hi = brackets[nrev]
    entry = dict(reversed_upstream_steps=nrev, patterns=[','.join(map(str, p)) for p in pats])
    passes = []
    for w in (hi, lo):
        res, *_ = certify_plan(N, tab, [(str(p), box_vertices(N, p), w) for p in pats])
        passes.append(all(r['negative'] == 0 for r in res))
    entry['passes_at_upper'] = passes[0]; entry['fails_at_lower'] = not passes[1]
    entry['bracket'] = [str(lo), str(hi)]
    # the polynomials in W (coefficient at a vertex) with a root in the bracket, and their factors there
    cols = sorted({j for p in pats for v in box_vertices(N, p) for j in col[tuple(v)]})
    fac = set()
    for i in range(vals.shape[0]):                       # one coefficient at a time (memory)
        Vi = np.array(vals[i, cols, :], dtype=float)
        flo = sum(Vi[:, k] * float(lo) ** k for k in range(Vi.shape[1]))
        fhi = sum(Vi[:, k] * float(hi) ** k for k in range(Vi.shape[1]))
        for row in {tuple(int(z) for z in vals[i, cols[j], :]) for j in np.where((flo < 0) & (fhi >= -1e-9))[0]}:
            for g, _ in sp.factor_list(sum(c * Wsym ** k for k, c in enumerate(row)))[1]:
                P = sp.Poly(g, Wsym)
                if P.degree() >= 1 and any(lo <= r <= hi for r in P.real_roots()):
                    fac.add(str(g))
    entry['critical_factors'] = sorted(fac)
    entry['threshold'] = {0: '4', 1: '3', 2: '(3 + sqrt 33)/2, root of W^2 - 3W - 6', 3: '3 + sqrt 19, root of W^2 - 6W - 10'}[nrev]
    out.append(entry)
    print(entry['reversed_upstream_steps'], entry['bracket'], entry['passes_at_upper'], entry['fails_at_lower'], entry['critical_factors'], flush=True)

json.dump(dict(
    motif='sharedP31 (Proposition 16): routes E1 A0->A1->A2->A3, P back, A3 B->Bp, P Bp->B',
    domains='one sign per step (single-kinase steps: all routes of a step carry the same net flux sign at a steady state); '
            'forward: v in [0, 1], reversed: v in [-1, 0]; zero flux v = 0 belongs to both closed boxes (harmless: each closed '
            'box is certified); the 16 boxes cover [-1, 1]^4',
    paper='W = 7 on the 14 patterns whose three upstream steps are not all reversed, W = 3 + sqrt 19 on the other 2 (certified)',
    classes=out,
    observation='the threshold of the vertex test depends only on the number of reversed upstream steps (0: 4, 1: 3, '
                '2: (3 + sqrt 33)/2, 3: 3 + sqrt 19), not on which steps nor on the direction of the downstream step; the '
                'certified W = 7 of the 14 patterns is therefore not sharp for the vertex test (research data, not a claim of '
                'the paper)'), open(os.path.join(rd, 'FLUX_DIRECTION_DOMAINS.json'), 'w'), indent=1)

json.dump(dict(
    arithmetic='review/lib/qsqrt.py: Q(sqrt d), sign of a + b sqrt d by the signs of a and b and, if they differ, a^2 against d b^2; '
               'review/lib/shared.py exact_signs: (3 + sqrt 19)^k = A_k + B_k sqrt 19 in integers, no floating point in any sign',
    thresholds=[dict(motif='sharedP31', W='3 + sqrt 19', minimal_polynomial='W^2 - 6W - 10', role='Proposition 16, all directions; '
                     'the critical coefficient x_A0 x_A3:B x_E1:A2 x_P:Bp vanishes there at 32 vertex points of each fully reversed box'),
                dict(motif='sharedPdd', W='7', minimal_polynomial='W - 7', role='Corollary 26 safe side (standalone and E1 clamped)'),
                dict(motif='sibP', W='1', minimal_polynomial='W - 1', role='Proposition 11'),
                dict(motif='parallelP', W='none', role='the vertex test passes for every W > 0 checked (no threshold)')]
    + [dict(motif='sharedP31', pattern_class=e['reversed_upstream_steps'], W=e['threshold'], bracket=e['bracket'],
            factors=e['critical_factors']) for e in out]),
    open(os.path.join(rd, 'ALGEBRAIC_THRESHOLDS.json'), 'w'), indent=1)

json.dump(dict(
    name='General Kernel Reduction Lemma', note='review/notes/GENERAL_KERNEL_LEMMA.md (statement, proof, scope)',
    assumptions=['reversible two-step routes E + S <-> E:S <-> E + Q on steps of ordered substrate chains',
                 'enzymes external (possibly shared over steps and families, possibly clamped) or forms of earlier families (feed-forward)',
                 'one complex per route; at least one kinase and one phosphatase route per step',
                 'all reversible mass-action rate constants (no extra thermodynamic constraint)'],
    conclusions=['kernel of S K~ given by alpha and v rows; dim = k; the listed laws are all the laws',
                 'kappa = det (S K~)[dep, dep] = (-1)^r prod sigma prod D; (-1)^r e_r prod x = prod sigma prod D det(L X R~)',
                 'realizable (v, alpha) = product of step polytopes {sum_K max(-v_K,0) + sum_P max(v_P,0) < 1} and (0,1)^routes',
                 'one rank-one update per step: coefficients affine per step block and per alpha; minima at vertices'],
    not_implied=['safety of a network (the sign of the coefficients is a separate vertex test)',
                 'composition beyond Theorem 7 (Lemmas 8-10 need the forest structure)',
                 'local exponential stability (the lemma is about the sign of e_r)'],
    instances_checked_exactly=dict(module_modes=18, composed_networks=5, shared_enzyme_cases=5)),
    open(os.path.join(rd, 'GENERAL_KERNEL_LEMMA.json'), 'w'), indent=1)

json.dump(dict(candidates=[
    dict(rows=['P9_scope-like counterexamples'], idea='the vertex test at W = 1 on sharedP31 has negative vertex values; a '
         'negative vertex value of the exact closure gives steady states near that vertex where the coefficient is negative, '
         'but a negative coefficient is not yet a wrong-sign state: a realization needs concentrations too', status='open'),
    dict(rows=['Theorem 18 family (n_up -> n_down)'], idea='the shared-phosphatase path for every (n_up, n_down): the kernel is 4 x 4 '
         'for all sizes (laws E1, P, A, B); the coefficient structure in (v, alpha) is the same as the universal formulas of '
         'Theorem 18 in other coordinates; a uniform-in-size vertex argument would replace the 846-pattern enumeration', status='not attempted'),
    dict(rows=['P143-P146, C157_d2 (Section S3)'], idea='see TRANSFER_KERNEL_CONNECTION: the long case analyses use transfer systems in '
         'other variables; whether they are vertex tests of kernel determinants in disguise is the first question of Phase C',
         status='open')]), open(os.path.join(rd, 'MINIMAL_REALIZATION_CANDIDATES.json'), 'w'), indent=1)

json.dump(dict(failed=[
    dict(what='a single uniform W for all flux directions of sharedP31 at W = 7', reason='the two fully reversed patterns fail '
         'at W = 7 and at 147/20 < 3 + sqrt 19 (exact); they need 3 + sqrt 19'),
    dict(what='Proposition 11 for multi-site cycles', reason='3-site + single sharing P: exact steady state with loadings <= 1 and '
         'F < 0 (verify_shared.py, row P9_scope); the vertex test at W = 1 also has negative values'),
    dict(what='the vertex test below the bounds', reason='sibP fails at W = 9/10, sharedPdd (standalone and clamped) at 69/10: '
         'W = 1 and W = 7 are where the test stops passing'),
    dict(what='several phosphatase routes per step in the code', reason='the lemma allows them; lib/compose.py implements one '
         'phosphatase route per step (no motif of the paper needs more)')]),
    open(os.path.join(rd, 'FAILED_GENERALIZATIONS.json'), 'w'), indent=1)
print('written')
