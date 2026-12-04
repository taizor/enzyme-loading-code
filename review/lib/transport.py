"""v2.14: the unified transport lemma of Section S3.8 (Lemmas S127, S128, S130, S133, the start for j even and the extra 1 of
Proposition S134 on the side that carries D X), built from the certified letter database, independently of code/.

A dead letter (g, v1, v2) on a tier of size n acts on the transported ratio r of a level-2 left vector by

    U block (lead l_0):  r = l_2/l_0 -> g r + v2 - v1 r1,  r1 = l_1/l_0;
    K block (lead l_4):  r = l_5/l_4 -> g r - v1 + v2 r1,  r1 = l_3/l_4            (Lemma S127; |r1| <= rho),

since l . D_{G,V}(x) = l_0 x_0 + l_1 x_1 + x_2 (G l_2 + V2 l_0 - V1 l_1) in the U block and
l_4 x_4 + l_3 x_3 + x_5 (G l_5 + V2 l_3 - V1 l_4) in the K block.

The invariant intervals at tier t are written [-A_t, B_t]:

    U block:  t even: A = D(X - 1) + kappa, B = D X + kappa;    t odd: A = D X + kappa, B = D(X - 1) + kappa;
    K block:  the mirror (t even: A = D X + kappa, B = D(X - 1) + kappa; t odd: A = D(X - 1) + kappa, B = D X + kappa),

with X_{t+1} = (n + 1) X_t + [t + 1 odd] n and kappa_{t+1} = (n + 1)(kappa_t + rho).

The one fact used everywhere (the affine rule): if r lies in [-(A - s_lo), B - s_hi] with shrinks s_lo, s_hi (of any sign),
the image lies in [-(A' - s'_lo), B' - s'_hi] with s'_side = |g| s_side~ + mu_side, where side~ = side for g >= 0 and the
other side for g < 0, and mu = (mu_lo, mu_hi) are the margins of the letter: the distance from the image of the full
interval to the interval at t + 1. All lemmas are statements about the table of margins (MARGINS); the propagation over any
number of tiers is this recursion.
"""
import json, os
import sympy as sp
import core_d as K

n = K.n
X, D, kap, rho, s_lo, s_hi = sp.symbols('X D kappa rho s_lo s_hi')
N, Y, E, Kv, R = sp.symbols('N Y E K R', nonnegative=True)
FREE = (N, Y, E, Kv, R)
SUB = {n: 1 + N, X: 2 + Y, D: 1 + E, kap: Kv, rho: R}       # n >= 1, X_t >= 2, D >= 1, kappa >= 0, rho >= 0
CARRIERS = ('C0:10/00', 'C0:10/01')
EXIT = {'U': 'FC', 'K': 'C1'}            # the exit letters of each block (Proposition S134)
BLOCKS = ('U', 'K')
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def letters():
    """{name: (g, v1, v2)} of the 24 single-variable middle generator letters (symbol n)"""
    db = K.load_db()
    gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
    gm = set(gc['types']['mid']['generators'])
    return {nm: tuple(sp.expand(x) for x in v[:3]) for nm, v in K.singles(db).items() if v[5] in gm}


def coeffs_sign(e, free=FREE, sub=SUB):
    """+1 if e >= 0 coefficientwise after SUB, -1 if <= 0, 0 if zero, None otherwise"""
    e = sp.expand(sp.sympify(e).subs(sub))
    if e == 0:
        return 0
    cs = sp.Poly(e, *free).coeffs()
    if all(c >= 0 for c in cs):
        return 1
    if all(c <= 0 for c in cs):
        return -1
    return None


def nonneg(e, free=FREE, sub=SUB):
    return coeffs_sign(e, free, sub) in (0, 1)


def interval(block, par, Xs=X, ks=kap):
    """(A, B) of [-A, B] at a tier of parity par"""
    lo_dx = (par == 1) if block == 'U' else (par == 0)     # the lower end carries D X
    return (D * Xs + ks, D * (Xs - 1) + ks) if lo_dx else (D * (Xs - 1) + ks, D * Xs + ks)


def dx_side(block, par):
    """the end of the interval at a tier of parity par that carries D X"""
    return 'lo' if interval(block, par)[0] == D * X + kap else 'hi'


def affine(block, let):
    """r -> c r + off + w r1"""
    g, v1, v2 = let
    return (g, v2, -v1) if block == 'U' else (g, -v1, v2)


def image(block, let, A, B, sl=0, sh=0):
    """(A', B') with the image of [-(A - sl), B - sh] equal to [-A', B'] (exact over |r1| <= rho)"""
    c, off, w = affine(block, let)
    sc, sw = coeffs_sign(c, (N,), {n: 1 + N}), coeffs_sign(w, (N,), {n: 1 + N})
    assert sc is not None and sw is not None
    aw = sw * w
    if sc >= 0:
        return sp.expand(c * (A - sl) - off + aw * rho), sp.expand(c * (B - sh) + off + aw * rho)
    return sp.expand(-c * (B - sh) - off + aw * rho), sp.expand(-c * (A - sl) + off + aw * rho)


def next_X(par1):
    return (n + 1) * X + (n if par1 == 1 else 0)


def target(block, par):
    """the interval at t + 1 for a source tier of parity par"""
    return interval(block, 1 - par, next_X(1 - par), (n + 1) * (kap + rho))


def margins(block, let, par, sl=0, sh=0):
    A1, B1 = target(block, par)
    Ai, Bi = image(block, let, *interval(block, par), sl, sh)
    return sp.expand(A1 - Ai), sp.expand(B1 - Bi)


def table():
    """{(block, name, par): (mu_lo, mu_hi)} for the 24 letters, both blocks and both parities of the source tier"""
    L = letters()
    return {(b, nm, par): margins(b, L[nm], par) for b in BLOCKS for nm in sorted(L) for par in (0, 1)}, L
