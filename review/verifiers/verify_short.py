"""v2.24: Proposition S150 (the short paths of Proposition S58), independently of code/ (notes/SHORT.md).

    python3 review/verifiers/verify_short.py

WORDS   from the database and the generator lists (certificates/generator_cones.json): start rows (closed: the first
        generators with one or two variables from INIT to the level-1 or level-2 states; open: the middle generators with two or
        three variables from the level-0 state), middle letters on tiers 1..T-2 (one-variable middle generators on L1 -> L1 and
        L2 -> L2, two-variable ones on L1 -> L2, the zero-variable letter on L2 -> L1), last generators (three variables from
        L1, two variables from L2, into the final state). Words of non-generator letters are nonnegative combinations of these
        (generator cones), so it suffices to treat the generators.
BOUNDS  closed T = 2: Theorem S47 (W* = max(a, r), r > b since q(b) < 0; checked against lib/h1). Otherwise the forms of the path (lib/h1 Path.forms: rule forms, last forms, the extra form): beta >= delta, so W* >= beta - 1;
        open paths: the forms of the extended path (n', n_0, ...) with beta nondecreasing in n', at n' = 1. Lower bounds: beta - 1,
        means of two, (3 beta_i + beta_k)/4 - 1 ... (all <= max beta - 1 <= W*). Some bound is >= 2 n_t - 1 on every tier, so the
        generator cones of Lemma S55 apply on every tier.
VALUES  every nonzero value (start row x middles x last column) has nonnegative coefficients after n_t = 1 + a_t, W = B + w for one
        lower bound B, or (closed paths) value - mu Q_i does, mu in {1, W, W + 1}, Q_i >= 0 for W >= W*.
        closed T = 2 (P172_c2), closed T = 3 (P172_c3), open T = 2 (P172_o2), open T = 3 (P172_o3).
ONE     (P172_1) the 26 last letters with an entry level 0 -> final: all coefficients > 0 after n = 1 + a, W = 2n - 1 + s; and
        2n - 1 < W*(n', n) for every n' >= 1 (the form 'L' of the two-tier path (n', n) has beta - 1 >= 3n - 1).
Writes review/out/ledger_short.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
import flint
from exact import check
import core_d as K
import h1

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
GEN = {t: set(gc['types'][t]['generators']) for t in gc['types']}
INIT, FIN, Z0 = '001001', '111111', '000000'
L1, L2 = K.L1, K.L2
E_ = {r['id']: K.s53(r) for t in ('first', 'mid', 'last') for r in db['types'][t]}
NC = {r['id']: K.ncols(r) for t in ('first', 'mid', 'last') for r in db['types'][t]}
IDS = {t: [r['id'] for r in db['types'][t]] for t in ('first', 'mid', 'last')}


def nn_sp(e, vars_):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vars_).coeffs())


# ---------------------------------------------------------------- ONE (P172_1)
aS, sS = sp.symbols('aS sS', nonnegative=True)
one = [i for i in IDS['last'] if any(x == Z0 and y == FIN for x, y in E_[i])]
check(len(one) == 26, f'ONE: 26 last letters with a level-0 -> final entry ({len(one)})')
for i in one:
    e = sp.expand(E_[i][(Z0, FIN)].subs(W, 2 * n - 1 + sS).subs(n, 1 + aS))
    check(e != 0 and all(x > 0 for x in sp.Poly(e, aS, sS).coeffs()), f'ONE: {i} positive for W >= 2n - 1')
A2s = sp.symbols('A2s0:2', nonnegative=True)
fo = h1.Path([('t', A2s[0]), ('t', A2s[1])]).forms()['L']
check(nn_sp(fo[0] - 1 - (3 * (1 + A2s[1]) - 1), A2s), "ONE: beta_L - 1 >= 3n - 1 for the two-tier path (n', n)")
led.append(dict(id='SHORT-ONE', status='ANALYTIC_PROOF', what='the 26 one-tier open problems are positive for W >= 2n - 1 < W*(n\', n)'))
print(f'ONE ({time.time() - t00:.0f}s)', flush=True)


# ---------------------------------------------------------------- VALUES
def run(typ, T):
    names = tuple(f'a{t}' for t in range(T)) + ('W', 'w')
    ctx = flint.fmpq_mpoly_ctx.get(names, 'lex')
    G = ctx.gens()
    gW, gw = G[T], G[T + 1]
    SA = sp.symbols(' '.join(names))
    SA = SA if isinstance(SA, tuple) else (SA,)
    zero = ctx.from_dict({})

    def tofl(e):
        e = sp.expand(e)
        if e == 0:
            return zero
        P = sp.Poly(e, *SA)
        return ctx.from_dict({tuple(int(x) for x in m): flint.fmpq(int(sp.Rational(c).p), int(sp.Rational(c).q)) for m, c in P.terms()})

    def sub(e, t):
        return sp.sympify(e).subs({n: 1 + SA[t], W: SA[T]})

    def blk(i, rows, cols, t):
        E = E_[i]
        return [[tofl(sub(E.get((r, c_), 0), t)) for c_ in cols] for r in rows]

    def row(i, src, cols, t):
        E = E_[i]
        return [tofl(sub(E.get((src, c_), 0), t)) for c_ in cols]

    if typ == 'closed':
        S1 = [row(i, INIT, L1, 0) for i in IDS['first'] if i in GEN['first'] and NC[i] == 1]
        S2 = [row(i, INIT, L2, 0) for i in IDS['first'] if i in GEN['first'] and NC[i] == 2]
    else:
        S1 = [row(i, Z0, L1, 0) for i in IDS['mid'] if i in GEN['mid'] and NC[i] == 2]
        S2 = [row(i, Z0, L2, 0) for i in IDS['mid'] if i in GEN['mid'] and NC[i] == 3]

    def dedup(V):
        d = {}
        for v in V:
            if all(x.is_zero() for x in v):
                continue
            d[tuple(str(x) for x in v)] = v
        return list(d.values())

    def vm(v, M):
        return [sum((v[i] * M[i][j] for i in range(9) if not v[i].is_zero() and not M[i][j].is_zero()), zero) for j in range(9)]

    V1, V2 = dedup(S1), dedup(S2)
    for t in range(1, T - 1):
        M11 = [blk(i, L1, L1, t) for i in IDS['mid'] if i in GEN['mid'] and NC[i] == 1]
        M22 = [blk(i, L2, L2, t) for i in IDS['mid'] if i in GEN['mid'] and NC[i] == 1]
        M12 = [blk(i, L1, L2, t) for i in IDS['mid'] if i in GEN['mid'] and NC[i] == 2]
        ME = [blk(i, L2, L1, t) for i in IDS['mid'] if NC[i] == 0]
        V1, V2 = dedup([vm(v, M) for v in V1 for M in M11] + [vm(v, M) for v in V2 for M in ME]), \
            dedup([vm(v, M) for v in V2 for M in M22] + [vm(v, M) for v in V1 for M in M12])
    R1 = [[tofl(sub(E_[i].get((s, FIN), 0), T - 1)) for s in L1] for i in IDS['last'] if i in GEN['last'] and NC[i] == 3]
    R2 = [[tofl(sub(E_[i].get((s, FIN), 0), T - 1)) for s in L2] for i in IDS['last'] if i in GEN['last'] and NC[i] == 2]
    # lower bounds of W*
    A = SA[:T]
    npr = sp.Symbol('npr', nonnegative=True)
    base = [('t', A[t]) for t in range(T)] if typ == 'closed' else [('t', npr)] + [('t', A[t]) for t in range(T)]
    forms = h1.Path(base).forms()
    vs = list(A) + ([npr] if typ == 'open' else [])
    Bs, QS = [], []
    if typ == 'closed' and T == 2:
        # Theorem S47: W* = max(a, r), a = n_1 (n_0 + 2) - 1, r the largest root of q(W) = W^2 - b W - (2 n_0 (n_1 + 1) - 1),
        # b = n_0 (n_1 + 2) - 2; q(b) < 0, so r > b. q is the form 0 of lib/h1 and a = beta_L - 1.
        n0_, n1_ = 1 + A[0], 1 + A[1]
        a_, b_ = n1_ * (n0_ + 2) - 1, n0_ * (n1_ + 2) - 2
        q = SA[T] ** 2 - b_ * SA[T] - (2 * n0_ * (n1_ + 1) - 1)
        be0, de0 = forms[0]
        check(sp.expand(q - ((SA[T] + 1) ** 2 - be0 * (SA[T] + 2) + de0)) == 0 and sp.expand(a_ - (forms['L'][0] - 1)) == 0, 'BOUNDS: Theorem S47 forms = lib/h1')
        check(nn_sp(-q.subs(SA[T], b_) - 1, A), 'BOUNDS: q(b) < 0')
        Bs, QS = [a_, b_], [q]
        forms = {}
    for k, (be, de) in forms.items():
        be, de = sp.expand(be), sp.expand(de)
        check(nn_sp(be - de, vs), f'BOUNDS: beta >= delta ({typ} T = {T}, form {k})')
        if typ == 'open':
            check(nn_sp(sp.diff(be, npr), vs), f'BOUNDS: beta nondecreasing in n\' ({typ} T = {T}, form {k})')
        Bs.append(sp.expand(be.subs(npr, 0)) - 1)
        if typ == 'closed':
            QS.append(sp.expand((SA[T] + 1) ** 2 - be * (SA[T] + 2) + de))
    for t in range(T):          # the generator cones (Lemma S55) hold for W >= 2 n_t - 1 on every tier
        check(any(nn_sp(Bk - (2 * (1 + A[t]) - 1), A) for Bk in Bs), f'BOUNDS: W* >= 2 n_{t} - 1 ({typ} T = {T})')
    cands = list(Bs) + [(Bs[i] + Bs[k]) / 2 for i in range(len(Bs)) for k in range(i + 1, len(Bs))]
    cands += [(3 * Bs[i] + Bs[k]) / 4 for i in range(len(Bs)) for k in range(len(Bs)) if i != k]
    WV = [tofl(cd) + gw for cd in cands]
    QF = [tofl(q) for q in QS]
    MULTS = [ctx.from_dict({(0,) * (T + 2): flint.fmpq(1)}), gW + 1, gW]
    cnt, bad, usedQ = 0, 0, 0
    for V, R in ((V1, R1), (V2, R2)):
        for v in V:
            for r in R:
                val = sum((v[i] * r[i] for i in range(9) if not v[i].is_zero() and not r[i].is_zero()), zero)
                if val.is_zero():
                    continue
                cnt += 1
                ok = any(all(x >= 0 for x in val.compose(*G[:T], Wv, gw).coeffs()) for Wv in WV)
                if not ok:
                    for Qf in QF:
                        for mu in MULTS:
                            if any(all(x >= 0 for x in (val - mu * Qf).compose(*G[:T], Wv, gw).coeffs()) for Wv in WV):
                                ok = True
                                break
                        if ok:
                            break
                    usedQ += ok
                bad += not ok
    return cnt, bad, usedQ, len(V1), len(V2)


EXPECT = {('closed', 2): 778, ('closed', 3): 27914, ('open', 2): 4567, ('open', 3): None}
IDMAP = {('closed', 2): 'SHORT-C2', ('closed', 3): 'SHORT-C3', ('open', 2): 'SHORT-O2', ('open', 3): 'SHORT-O3'}
for (typ, T), exp in EXPECT.items():
    cnt, bad, usedQ, nv1, nv2 = run(typ, T)
    check(bad == 0, f'VALUES: {typ} T = {T}: {bad} failures')
    if exp is not None:
        check(cnt == exp, f'VALUES: {typ} T = {T}: {cnt} nonzero values (expected {exp})')
    led.append(dict(id=IDMAP[(typ, T)], status='ANALYTIC_PROOF', what=f'{typ} paths, T = {T}: {cnt} nonzero values of generator words, all >= 0 '
                    f'above W* ({usedQ} with a threshold form)'))
    print(f'VALUES {typ} T = {T}: {cnt} nonzero values, {usedQ} with Q, vectors {nv1} + {nv2} ({time.time() - t00:.0f}s)', flush=True)
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_short.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
