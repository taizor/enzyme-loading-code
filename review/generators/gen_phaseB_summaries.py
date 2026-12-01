"""Phase B (B7): the datasets COMPOSITION_IDENTITIES, COMPRESSION_CANDIDATES and the Theorem 18 part of
CRITICAL_EQUALITIES, from the last verifier run (review/out/) and research/theorem18_structure.json.

    python3 review/generators/gen_phaseB_summaries.py   (after python3 review/verify.py --certificates)
"""
import json, os
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out, rd = os.path.join(R_, 'out'), os.path.join(R_, 'research')
comp = json.load(open(os.path.join(out, 'ledger_composition.json')))
nets = json.load(open(os.path.join(out, 'composition_networks.json')))
json.dump(dict(
    convention='F = det(L X R~) with laws ordered (conserved external enzymes, then families) and free coordinates in the '
               'same order; (-1)^r e_r prod x = prod sigma prod D * F for modules and composed networks alike (kappa identity)',
    identities={
        'Lemma 8': 'F = F_down^clamped * F_up|_{x_y=0} + F_down^standalone * dF_up/dx_y',
        'Lemma 9': 'F = sum_S F_down(S) prod_{i in S} dF_i/dx_{y_i} prod_{i not in S} F_i|_{x_{y_i}=0}',
        'Lemma 10': 'F = F_up|0 prod_j F_j^c + dF_up/dx_y (x_y prod_j F_j^c + sum_j gamma_j prod_{i != j} F_i^c), F_j^s = x_y F_j^c + gamma_j',
        'induction': 'Lemma 8 with a composed upstream part (chain of three single cycles)'},
    substituted_vs_unsubstituted='the identities hold before the loading substitution of the connecting form y; x_y has '
        'degree <= 1 in F_up and occurs downstream only in y\'s law row of the standalone F (coefficient: the clamped F); '
        'the substitution x_y = u_y + W sum of its complexes is made once, after all branches are attached',
    verified=comp, networks=nets), open(os.path.join(rd, 'COMPOSITION_IDENTITIES.json'), 'w'), indent=1)

json.dump(dict(
    done=[dict(rows=['T5_mod', 'T5_conv'], before='exact_suite.py: up to 71 M monomials per mode, flux rays per pattern; '
               'T5_conv estimated at 600 min', after='k x k kernel determinants (k <= 4) and a vertex check of multi-affine '
               'coefficients: all 18 modes in about 16 s of computation, 220 s with the symbolic kernel check (verify_modules.py)')],
    candidates=[
        dict(rows=['P9'], what='Proposition 11 (parallel and sibling sharing of single-site cycles)',
             idea='a shared phosphatase across two families: one law for P, one balance per step; the kernel is still affine '
                  'in each step\'s v (rank one per step), so the same vertex check applies', status='not attempted'),
        dict(rows=['C174_clamped', 'P15_W7'], what='shared phosphatase along a path at W = 7 and W = 3 + sqrt 19',
             idea='kernel determinant of the shared-phosphatase network in (v, alpha); the vertex check at a fixed W; '
                  'irrational W needs exact arithmetic in Z[sqrt 19]', status='not attempted'),
        dict(rows=['T18_*'], what='Theorem 18', idea='already reduced by the paper to 4 x 4 determinants with symbolic '
             'positions (verify_theorem18.py)', status='independent verifier exists'),
        dict(rows=['Section 4.11 / S3 rows (P1xx, L1xx, B_*)'], what='the long case analyses of Online Resource 1',
             idea='no reduction of this kind is known; they rest on the original programs', status='open')]),
    open(os.path.join(rd, 'COMPRESSION_CANDIDATES.json'), 'w'), indent=1)

ce = json.load(open(os.path.join(rd, 'CRITICAL_EQUALITIES.json')))
t18 = json.load(open(os.path.join(rd, 'theorem18_structure.json')))
vv = t18['vertex_values']
ce['theorem18'] = dict(source='research/theorem18_structure.json', vertex_values=len(vv),
                       zero_at_W_eq_a_for_all_sizes=[v['id'] for v in vv if v.get('zero_at_W_eq_a_for_all_sizes')],
                       divisible_by_c_rr=[v['id'] for v in vv if v.get('divisible_by_c_rr')],
                       by_kind={k: sum(1 for v in vv if v['kind'] == k) for k in sorted({v['kind'] for v in vv})})
json.dump(ce, open(os.path.join(rd, 'CRITICAL_EQUALITIES.json'), 'w'), indent=1, sort_keys=True)
print('written COMPOSITION_IDENTITIES, COMPRESSION_CANDIDATES, CRITICAL_EQUALITIES (theorem18 part)')
