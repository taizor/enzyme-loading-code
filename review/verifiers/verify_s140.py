"""v2.25: Proposition S140 (open start, three-variable first letter), independently of code/ (notes/S140.md).

    python3 review/verifiers/verify_s140.py

LETTERS  the 28 single-variable letters: |g| <= n + 1 and |g| + |a| + |b| <= 2n + 1, so m = max(|z|, 1) with z = kp / lead
         (Lemma S93: z -> g z + e.(a, b), |e_i| <= 1 when the lead dominates) obeys m' + 1 <= (n + 1)(m + 1), hence
         |z| <= (m_0 + 1) M - 1, M = prod_{1 <= i <= L - 1} (n_i + 1); carriers W - g - |a| - |b| >= 1 for W >= 2n.
BOUND    in the extended path (n', n_0, ..., n_L) the rule form of the tier of n_0 has c = n' >= 1, d = 1, so beta >= n_0 M (3 n_L + 4)
         (identity, cross-check against lib/domains.rule); with W* + 1 > beta (S113-WSTAR), W* > n_0 M (3 n_L + 4) - 2 =: W_b
         for every n' >= 1.
STARTS   the middle generators with three variables from the level-0 state: KU rows kt >= |pt| > ..., PU rows pt >= |kt|, KP
         rows kp >= ||lead||; at W >= W_b (n_0, n_L >= 1, M >= 2).
VALUES   every (start row, last-generator row) of the KU and PU laws: lead G_lead - |other| |G_other| - |G_kp| ((max(|kp_0|, lead)
         + lead) M - lead) has nonnegative coefficients at W = W_b + w; KP parts q_k >= ||q_l||_1; alive KP rows keep kp >=
         ||lead|| (entries: W lead >= (max(|kp_0|, lead) + lead) M + lead).
Writes review/out/ledger_s140.json.
"""
import json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import domains

t00 = time.time()
led = []
n, W = K.n, K.W
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
SL = K.singles(db)
uN = sp.Symbol('uN', nonnegative=True)


def nn(e, vs):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vs).coeffs())


# ---------------------------------------------------------------- LETTERS
for nm, (g, a, b, *_r) in SL.items():
    gg, aa, bb = (sp.expand(e.subs(n, 1 + uN)) for e in (g, a, b))
    nv = 1 + uN
    check(all(nn(nv + 1 - s * gg, (uN,)) for s in (1, -1)), f'LETTERS: |g| <= n + 1 for {nm}')
    check(all(nn(2 * nv + 1 - s0 * gg - s1 * aa - s2 * bb, (uN,)) for s0 in (1, -1) for s1 in (1, -1) for s2 in (1, -1)), f'LETTERS: |g| + |a| + |b| <= 2n + 1 for {nm}')
    if nm.startswith('C0'):
        check(all(nn(2 * nv - gg - s1 * aa - s2 * bb - 1, (uN,)) for s1 in (1, -1) for s2 in (1, -1)), f'LETTERS: carrier {nm}')
mS, gS = sp.symbols('mS gS', nonnegative=True)        # m = 1 + mS >= 1, |g| = gS <= n + 1, |a| + |b| <= 2n + 1 - |g|
# m' <= |g| m + 2n + 1 - |g| = |g| (m - 1) + 2n + 1 <= (n + 1)(m - 1) + 2n + 1 = (n + 1)(m + 1) - 1 (linear in |g| <= n + 1)
for gv in (0, 2 + uN):
    check(nn((2 + uN) * (2 + mS) - 1 - (gv * mS + 2 * (1 + uN) + 1), (uN, mS)), 'LETTERS: m\' + 1 <= (n + 1)(m + 1) at the ends of |g|')
led.append(dict(id='S140-LETTERS', status='ANALYTIC_PROOF', what='|g| <= n + 1, |g| + |a| + |b| <= 2n + 1 (28 letters): |z| <= (m_0 + 1) M - 1; carriers keep kp >= ||lead|| for W >= 2n'))

# ---------------------------------------------------------------- BOUND
c_, P_, S_, nL_, M_, n0_ = sp.symbols('c_ P_ S_ nL_ M_ n0_', nonnegative=True)
beta = n0_ * ((1 + c_) * M_ * (nL_ + 2) + 2 * 1 * M_ * (nL_ + 1)) + S_          # c = n' = 1 + c_, d = 1, P_{i+1} = M (n_L + 1)
check(nn(beta - n0_ * M_ * (3 * nL_ + 4), (c_, M_, nL_, S_, n0_)), 'BOUND: beta >= n_0 M (3 n_L + 4)')
rnd = random.Random(5)
for _ in range(300):
    ns = [rnd.randint(1, 5) for _ in range(rnd.randint(3, 8))]
    L = len(ns) - 1
    be, de = domains.rule(ns)[1]
    M = domains.pr(ns, 2, L - 1)
    check(be >= ns[1] * M * (3 * ns[L] + 4), 'BOUND: cross-check against lib/domains.rule (tier of n_0 in the extended path)')
led.append(dict(id='S140-BOUND', status='ANALYTIC_PROOF', what='W*(n\', n_0, ..., n_L) > n_0 M (3 n_L + 4) - 2 for every n\' >= 1 (rule form of the tier of n_0, S113-WSTAR)'))
print(f'LETTERS, BOUND ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- STARTS, VALUES
n0, nL, Ms, a0, aL, mM, w = sp.symbols('n0 nL M a0 aL mM w', nonnegative=True)
SUB = {n0: 1 + a0, nL: 1 + aL, Ms: 2 + mM}
Wb = n0 * Ms * (3 * nL + 4) - 2
VS = (a0, aL, mM, w)


def poly(e):
    return sp.Poly(sp.expand(sp.sympify(e).subs({W: Wb + w}).subs(SUB)), *VS)


def sign(e):
    if sp.expand(e) == 0:
        return 0
    c = poly(e).coeffs()
    return 1 if all(x >= 0 for x in c) else (-1 if all(x <= 0 for x in c) else None)


def absbound(e):
    """an upper bound of |e| on the domain: the substituted polynomial with absolute coefficients"""
    return sum(abs(cf) * sp.Mul(*[v ** k for v, k in zip(VS, m)]) for m, cf in poly(e).terms())


def A(e):
    """|e| (sign fixed on the domain) or an upper bound, as a polynomial in the domain variables"""
    sg = sign(e)
    return poly(sg * e).as_expr() if sg is not None else absbound(e)


check(nn(sp.expand((Wb - 2 * (Ms - 1)).subs(SUB)), (a0, aL, mM)), 'STARTS: W_b >= 2 n_t for n_t <= M - 1 (carriers)')
GM = set(gc['types']['mid']['generators'])
starts, nstart = set(), 0
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 3:
        E = K.s53(r)
        v = [sp.expand(sp.sympify(E.get(('000000', s), 0)).subs(n, n0)) for s in K.L2]
        if any(e != 0 for e in v):
            nstart += 1
            for i in range(3):
                if any(e != 0 for e in v[3 * i:3 * i + 3]):
                    starts.add((i,) + tuple(v[3 * i:3 * i + 3]))
check(nstart == 106, f'STARTS: 106 three-variable middle generators from the level-0 state ({nstart})')
grows = set()
cols = K.last_cols(db, set(gc['types']['last']['generators']))
check(len(cols) == 33, 'VALUES: 33 last generators with a level-2 column')
for _, c in cols:
    c = [sp.expand(sp.sympify(e).subs(n, nL)) for e in c]
    for i in range(3):
        if any(e != 0 for e in c[3 * i:3 * i + 3]):
            grows.add((i,) + tuple(c[3 * i:3 * i + 3]))
nv = nkp = 0
for st in sorted(starts, key=str):
    i, kt, pt, kp0 = st
    if i == 2:
        check(all(sign(kp0 - s * x) in (0, 1) for x in (kt, pt) for s in (1, -1)) and sign(kp0) == 1, f'STARTS: KP row {st}')
        continue
    l, o = (kt, pt) if i == 0 else (pt, kt)
    check(sign(l) == 1 and all(sign(l - s * o) in (0, 1) for s in (1, -1)), f'STARTS: lead of {st} dominant')
    sk = sign(kp0)
    if sk is None:
        mx = absbound(kp0) + poly(l).as_expr()
    else:
        akp = sk * kp0
        dm = sign(akp - l)
        mx = akp if dm in (0, 1) else (l if dm == -1 else akp + l)
    zb = (mx + l) * Ms - l                                    # |kp at the cut| <= lead ((m_0 + 1) M - 1)
    check(sign(W * l - zb - l) in (0, 1), f'VALUES: an entry from {st} has kp >= ||lead||')
    for g in grows:
        if g[0] != i:
            continue
        _, Gk, Gp, Gq = g
        Gl, Go = (Gk, Gp) if i == 0 else (Gp, Gk)
        B = poly(l * Gl).as_expr() - A(o) * A(Go) - A(Gq) * poly(zb).as_expr()
        check(nn(B, VS), f'VALUES: {st} x {g}')
        nv += 1
for g in grows:
    if g[0] == 2:
        _, a_, b_, q = g
        check(nn(poly(q).as_expr() - A(a_) - A(b_), VS), f'VALUES: KP part {g}')
        nkp += 1
led.append(dict(id='S140-VALUES', status='ANALYTIC_PROOF', what=f'{len(starts)} start rows x {len(grows)} generator rows: {nv} KU/PU bounds and {nkp} KP parts nonnegative for W >= n_0 M (3 n_L + 4) - 2'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s140.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
