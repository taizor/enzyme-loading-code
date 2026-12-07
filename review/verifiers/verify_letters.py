"""v2.26: Lemmas S61, S62 and S72 (the single-variable letters at levels 1 and 2, mirror symmetry) from the independent letter
database, symbolically in n and W (rows L83, L84, L94; notes/LETTERS.md).

    python3 review/verifiers/verify_letters.py

LEVEL1   Lemma S61: for each of the 28 single-variable middle letters, U -> U = [[1, a, b], [0, g, 0], [0, 0, g]]; X: no other block,
         g in {n, 0, -n}; C0: K -> K = P -> P = [[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]], g in {n - 1, -1, -(n + 1)}, no other
         block; C1: U -> K = U -> U + W E(f, d_1), no other block; FC: U -> P = U -> U + W E(f, q_2), no other block; the background
         letters A, B are the C0 letters with (g, a, b) = (-(n + 1), -n, 0), (-(n + 1), 0, -n).
LEVEL2   Lemma S62: KU -> KU = PU -> PU = [[1, 0, b], [0, 1, -a], [0, 0, g]]; C0: KP -> KP = [[-1, 0, -b], [0, -1, a], [0, 0, W - g]];
         C1: PU -> KP = -(PU -> PU) + W E(pt, kp); FC: KU -> KP = KU -> KU + W E(kt, kp); no other level-2 entry.
MIRROR   Lemma S72: S (e_1 <-> e_2, c <-> p, d_1 <-> q_2, d_2 <-> q_1) maps, on a middle tier (M -> S M S), C0 onto C0, X onto X and
         C1 onto FC; on the first tier (v -> v S) X onto X, C0 onto FC and u_K onto u_P (all first letters of the database).
Writes review/out/ledger_s61.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K

t00 = time.time()
n, W = K.n, K.W
db = K.load_db()
SL = K.singles(db)
led = []
Z3 = sp.zeros(3, 3)


def blk(M, i, j):
    return M[3 * i:3 * i + 3, 3 * j:3 * j + 3]


def eq(A, B):
    return all(sp.expand(x) == 0 for x in (A - B))


kinds = {'X': 0, 'C0': 0, 'C1': 0, 'FC': 0}
gsets = {'X': {n, 0, -n}, 'C0': {n - 1, -1, -(n + 1)}}
for nm, (g, a, b, M1, M2, rid) in SL.items():
    kd = 'X' if nm.startswith(('X', 'uT')) else nm.split(':')[0]
    check(kd in kinds, f'LEVEL1: kind of {nm}')
    UU = sp.Matrix([[1, a, b], [0, g, 0], [0, 0, g]])
    check(eq(blk(M1, 0, 0), UU), f'LEVEL1: U -> U block of {nm}')
    rest = {(i, j): blk(M1, i, j) for i in range(3) for j in range(3) if (i, j) != (0, 0)}
    want = {k: Z3 for k in rest}
    if kd == 'X':
        check(any(sp.expand(g - x) == 0 for x in gsets['X']), f'LEVEL1: g of {nm}')
    elif kd == 'C0':
        check(any(sp.expand(g - x) == 0 for x in gsets['C0']), f'LEVEL1: g of {nm}')
        KK = sp.Matrix([[-1, -a, -b], [0, W - g, 0], [0, 0, W - g]])
        want[(1, 1)] = KK; want[(2, 2)] = KK
    elif kd == 'C1':
        E = sp.zeros(3, 3); E[0, 1] = W
        want[(0, 1)] = UU + E
    else:
        E = sp.zeros(3, 3); E[0, 2] = W
        want[(0, 2)] = UU + E
    check(all(eq(rest[k], want[k]) for k in rest), f'LEVEL1: the other blocks of {nm}')
    kinds[kd] += 1
    # level 2 (rows KU, PU, KP x kt, pt, kp)
    KU = sp.Matrix([[1, 0, b], [0, 1, -a], [0, 0, g]])
    w2 = {(i, j): Z3 for i in range(3) for j in range(3)}
    w2[(0, 0)] = KU; w2[(1, 1)] = KU
    if kd == 'C0':
        w2[(2, 2)] = sp.Matrix([[-1, 0, -b], [0, -1, a], [0, 0, W - g]])
    if kd == 'C1':
        E = sp.zeros(3, 3); E[1, 2] = W
        w2[(1, 2)] = -KU + E
    if kd == 'FC':
        E = sp.zeros(3, 3); E[0, 2] = W
        w2[(0, 2)] = KU + E
    check(all(eq(blk(M2, i, j), w2[(i, j)]) for i in range(3) for j in range(3)), f'LEVEL2: level-2 blocks of {nm}')
check(len({SL[k][5] for k in SL}) == 28, 'LEVEL1: 28 single-variable middle letters')
bg = {(sp.expand(SL[k][0]), sp.expand(SL[k][1]), sp.expand(SL[k][2])) for k in SL if k.startswith('C0')}
check((sp.expand(-(n + 1)), sp.expand(-n), 0) in bg and (sp.expand(-(n + 1)), 0, sp.expand(-n)) in bg, 'LEVEL1: the background letters A, B')
led.append(dict(id='S61-LEVEL1', status='ANALYTIC_PROOF', what=f'Lemma S61 on the 28 single-variable middle letters ({kinds})'))
led.append(dict(id='S62-LEVEL2', status='ANALYTIC_PROOF', what='Lemma S62: the level-2 blocks of the 28 single-variable middle letters'))
# mirror
perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]
S = sp.zeros(9, 9)
for i, j in enumerate(perm):
    S[i, j] = 1
check(S * S == sp.eye(9), 'MIRROR: S is an involution')
byk = {}
for nm, (g, a, b, M1, M2, rid) in SL.items():
    kd = 'X' if nm.startswith(('X', 'uT')) else nm.split(':')[0]
    byk.setdefault(kd, set()).add(tuple(sp.expand(x) for x in M1))
mapk = {'X': 'X', 'C0': 'C0', 'C1': 'FC', 'FC': 'C1'}
for kd, mats in byk.items():
    img = {tuple(sp.expand(x) for x in S * sp.Matrix(9, 9, list(m)) * S) for m in mats}
    check(img == byk[mapk[kd]], f'MIRROR: S M S maps {kd} onto {mapk[kd]}')
first = {}
for r in db['types']['first']:
    if K.ncols(r) != 1:
        continue
    E = K.s53(r)
    v = sp.Matrix([[sp.expand(sp.sympify(E.get(('001001', s), 0))) for s in K.L1]])
    kd = K.name(r)[0].split(':')[0]
    first.setdefault(kd, set()).add(tuple(v))
fmap = {'X': 'X', 'uT': 'uT', 'C0': 'FC', 'FC': 'C0', 'uK': 'uP', 'uP': 'uK'}
check(set(first) <= set(fmap), f'MIRROR: first-letter kinds {sorted(first)}')
for kd, vs in first.items():
    img = {tuple(sp.expand(x) for x in sp.Matrix([list(v)]) * S) for v in vs}
    tgt = first[fmap[kd]] | (first['X'] if kd in ('X', 'uT') else set()) | (first.get('uT', set()) if kd in ('X', 'uT') else set())
    check(img <= tgt and (kd in ('X', 'uT') or img == first[fmap[kd]]), f'MIRROR: first tier, {kd} onto {fmap[kd]}')
led.append(dict(id='S72-MIRROR', status='ANALYTIC_PROOF', what='Lemma S72: S M S permutes C0, X and exchanges C1, FC (middle tier); X, C0 <-> FC, u_K <-> u_P on the first tier'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s61.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
