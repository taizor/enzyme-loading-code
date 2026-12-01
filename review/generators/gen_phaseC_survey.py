"""C0 (v2.6): structural survey for Phase C (Theorem 25 / Theorem S151 and the long rows of Section S3).

    python3 review/generators/gen_phaseC_survey.py
writes research/PHASE_C_SURVEY.json (rows P143-P146, C157_d2: scripts, shared building blocks with their own
description, times, chunking, evidence status, recurring techniques by keyword) and research/TRANSFER_KERNEL_CONNECTION.json.
Reads code/ as text only (nothing is executed).
"""
import ast, csv, json, os, re
from itertools import combinations
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(R_)
pm = {r['id']: r for r in csv.DictReader(open(os.path.join(R_, 'PROOF_MAP.tsv')), delimiter='\t')}
ob = {r['obligation']: r for r in csv.DictReader(open(os.path.join(R_, 'OBLIGATIONS.tsv')), delimiter='\t')}
ROWS = ['P143', 'P144', 'P144_dom', 'P145', 'P145_c2', 'P146a', 'P146b_c2', 'P146b_top', 'P146b_j1', 'C157_d2']
KEYS = {'parity / even-odd classes': r'\b(odd|even|parity)\b', 'Bellman chain / dynamic programming': r'bellman|\bdp\b|backward',
        'cone generators / nonnegative generators': r'cone|generator', 'dominance': r'domin', 'dead / pruned states': r'dead|prune',
        'hull / vertex values': r'hull|vertex', 'transfer / letters': r'transfer|letter', 'change of variables / shift': r'shift|substitut'}


def doc(path):
    try:
        d = ast.get_docstring(ast.parse(open(path).read()))
        return (d or '').strip().split('\n')[0][:200]
    except Exception:
        return ''

rows, blocks = [], {}
for i in ROWS:
    r = pm[i]
    files = r['files'].split()
    text = ''.join(open(os.path.join(HERE, 'code', f), errors='replace').read() for f in files if os.path.exists(os.path.join(HERE, 'code', f)))
    rows.append(dict(row=i, results=r['results'], minutes_estimate=int(r['minutes']), python_lines=int(r['python_lines']),
                     builds=r['builds'].split(','), scripts=files, evidence=ob[i]['status'],
                     techniques={k: len(re.findall(p, text, re.I)) for k, p in KEYS.items()}))
    for f in files:
        blocks.setdefault(f, []).append(i)
shared = {f: dict(rows=v, description=doc(os.path.join(HERE, 'code', f))) for f, v in sorted(blocks.items()) if len(v) >= 3}
json.dump(dict(rows=rows, shared_building_blocks=shared,
               reading='keyword counts locate techniques in the scripts; they are not an analysis. The building blocks used by '
                       'three or more of these rows are the first candidates for one independent implementation in Phase C.'),
          open(os.path.join(R_, 'research', 'PHASE_C_SURVEY.json'), 'w'), indent=1)

# the 20 states of Lemma S52 as boundary data of a Laplace expansion of det(L X R~)
states = [(a, b) for j in range(4) for a in combinations('KPU', j) for b in combinations(['zK', 'zP', 'Pt'], j)]
json.dump(dict(
    status='preliminary (C0): a structural identification, not yet used in any proof',
    identification='Lemma S52 writes each coefficient of the universal vertex formula (K and P on every tier) as a product of '
                   '20 x 20 tier matrices. In the language of the General Kernel Reduction Lemma, the ring coordinates are the '
                   'kernel coordinates (laws K, P, U_0..U_L; rows z_K, z_P and one coordinate P_t per tier), and the formula is a '
                   'generalized Laplace expansion of the kernel determinant det(L X R~) along the tiers: each tier touches only '
                   '{U_(t-1), U_t, K, P} x {P_(t-1), P_t, z_K, z_P}, so a cut after tier t is described by which of K, P, U_t '
                   'and which of z_K, z_P, P_t are already used, with equal numbers (the determinant needs square blocks).',
    count='sum_j C(3, j)^2 = 1 + 9 + 9 + 1 = 20 of the 2^6 = 64 subsets; the other 44 vanish by cardinality alone',
    states=[dict(laws=list(a), rows=list(b)) for a, b in states],
    questions_for_phase_C=[
        'which states are unreachable or unobservable for the vertex letters (exact, for all parameters, not by rank at a size)',
        'whether the three 3-state blocks of the proof of Theorem S53 are the cardinality-1 and -2 levels with a fixed U/P bit',
        'whether the parity classes of P144-P146 are the alternation of the U_t / P_t bits along the word',
        'whether the vertex test of the General Lemma (multi-affine coefficients, box vertices) gives the vertex letters directly',
        'equivalence of states with the same terminal evaluation (an exact quotient of the transfer)']),
    open(os.path.join(R_, 'research', 'TRANSFER_KERNEL_CONNECTION.json'), 'w'), indent=1)
print(len(rows), 'rows;', len(shared), 'shared building blocks;', len(states), 'states')
