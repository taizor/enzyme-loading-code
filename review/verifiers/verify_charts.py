"""v2.15 (in progress): chart lemmas for segments and prefixes (rows C157_charts, C157_d1; notes/CHARTS.md), independently of
code/.

    python3 review/verifiers/verify_charts.py

Reads lib/exact.py only; nothing under code/, no floating point.

A segment is a run of consecutive tiers; (e, g) = (E_1, E_0) are its odd and even X offsets (X after the segment = Q X before
+ e, Q = 1 + e + g). Appending a tier of size n on an odd tier: (e, g) -> ((n + 1) e + n, (n + 1) g); on an even tier:
((n + 1) e, (n + 1) g + n).

SEG     for a segment of at least two tiers, all of size at most m, ending on an odd tier:
            e >= 1, g >= 2, (2m + 1) g - e >= 1, 2m e - g >= 0,
        and the mirror (e <-> g) when it ends on an even tier. Proof: the two-tier and three-tier bases, and the step that
        appends an (even, odd) pair of tiers (resp. (odd, even)); the step is multilinear in the two new sizes, so the
        four vertices n in {1, m} suffice; each conclusion is a nonnegative combination of the hypotheses.
ONES    a segment of ones: the exact families (Ev, Eo, Ov, Oo) by the same two-step recursion.
PREFIX  the prefix 0..j-1 (from X_{-1} = 1): c_j = Pi_j - d_j satisfies c_{i+1} = (n_i + 1) c_i + [i odd] - [i + 1 odd],
        c_0 = 1, and D_j = 2 c_j - Pi_j >= n_0 - 1 >= 0 (j = 1), D_j >= 2 (j >= 2); for prefixes of ones 3 c_j = 2 Pi_j + (-1)^j.
REGRESS exhaustive regression for sizes <= 4 and lengths <= 7.
Writes review/out/ledger_charts.json.
"""
import itertools, json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check

t00 = time.time()
led = []


def app(e, g, n, odd):
    return ((n + 1) * e + n, (n + 1) * g) if odd else ((n + 1) * e, (n + 1) * g + n)


def nonneg(expr, syms):
    expr = sp.expand(expr)
    return expr == 0 or all(c >= 0 for c in sp.Poly(expr, *syms).coeffs())


# ---------------------------------------------------------------- SEG
M, E, G, H1, H2, x0, x1, x2 = sp.symbols('M E G H1 H2 x0 x1 x2', nonnegative=True)
m = 1 + M                                    # m >= 1
VERT = (lambda: 1, lambda: m)                # the sizes at the vertices of [1, m]
ncase = 0
for end_odd in (True, False):
    # the invariants of a segment ending odd: e >= 1, g >= 2, (2m + 1) g - e >= 1, 2m e - g >= 0 (mirror for even)
    def inv(e, g):
        a, b = (e, g) if end_odd else (g, e)
        return [a - 1, b - 2, (2 * m + 1) * b - a - 1, 2 * m * a - b]
    # bases: (other, last) and (last-parity, other, last), sizes at the vertices
    for v1, v2 in itertools.product(VERT, VERT):
        e, g = app(0, 0, v1(), not end_odd)
        e, g = app(e, g, v2(), end_odd)
        check(all(nonneg(q, (M,)) for q in inv(e, g)), f'SEG base, two tiers, end odd {end_odd}')
        ncase += 1
        for v0 in VERT:
            e, g = app(0, 0, v0(), end_odd)
            e, g = app(e, g, v1(), not end_odd)
            e, g = app(e, g, v2(), end_odd)
            check(all(nonneg(q, (M,)) for q in inv(e, g)), f'SEG base, three tiers, end odd {end_odd}')
            ncase += 1
    # step: (e, g) with the invariants, written through slack variables; append (other parity, last parity)
    # odd ending: a = e, b = g with a = 1 + E, b = 2 + G, H1 = (2m + 1) b - a - 1, H2 = 2m a - b: eliminate E, G
    a_, b_ = sp.symbols('a_ b_')
    for v1, v2 in itertools.product(VERT, VERT):
        e0, g0 = (a_, b_) if end_odd else (b_, a_)
        e, g = app(e0, g0, v1(), not end_odd)
        e, g = app(e, g, v2(), end_odd)
        for q in inv(e, g):
            q = sp.expand(q)
            # q is linear in (a_, b_); write q = alpha (a_ - 1) + beta (b_ - 2) + gamma ((2m + 1) b_ - a_ - 1) + eta (2m a_ - b_) + r
            # with alpha, beta, gamma, eta, r >= 0: solve with alpha = beta = 0 first, then with gamma = eta = 0
            ca, cb, c0 = q.coeff(a_), q.coeff(b_), q.subs({a_: 0, b_: 0})
            ok = False
            for mode in ('cone', 'box', 'mix'):
                if mode == 'cone':        # gamma ((2m+1) b - a - 1) + eta (2m a - b): ca = -gamma + 2m eta, cb = (2m+1) gamma - eta
                    det = 2 * m * (2 * m + 1) - 1
                    gam = sp.cancel((2 * m * cb + ca) / det); eta = sp.cancel((cb + (2 * m + 1) * ca) / det)
                    r = sp.cancel(c0 + gam)
                    num = [sp.fraction(sp.together(x))[0] for x in (gam, eta, r)]
                    ok = all(nonneg(x, (M,)) for x in num)
                elif mode == 'box':       # alpha (a - 1) + beta (b - 2)
                    r = sp.expand(c0 + ca + 2 * cb)
                    ok = nonneg(ca, (M,)) and nonneg(cb, (M,)) and nonneg(r, (M,))
                else:                     # alpha (a - 1) + eta (2m a - b): ca = alpha + 2m eta, cb = -eta
                    eta = -cb; alpha = sp.expand(ca - 2 * m * eta); r = sp.expand(c0 + alpha)
                    ok = nonneg(eta, (M,)) and nonneg(alpha, (M,)) and nonneg(r, (M,))
                if ok:
                    break
            check(ok, f'SEG step, end odd {end_odd}: {q} is not a nonnegative combination of the invariants')
            ncase += 1
led.append(dict(id='CH-SEG', status='ANALYTIC_PROOF',
                what=f'segments of >= 2 tiers of size <= m ending odd: e >= 1, g >= 2, (2m+1) g - e >= 1, 2m e - g >= 0 (mirror for even); bases and the two-tier step at the vertices of the sizes ({ncase} cases)'))
print(f'SEG: {ncase} cases ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- ONES (exact families of a segment of ones)
# ending odd: (e, g) = (v, 2v) [even length] or (2v + 1, v) [odd length]; ending even: (2v, v) [even] or (v, 2v + 1) [odd]
v = sp.Symbol('v', nonnegative=True)
fam = {(True, 0): (v, 2 * v), (True, 1): (2 * v + 1, v), (False, 0): (2 * v, v), (False, 1): (v, 2 * v + 1)}
for (end_odd, oddlen), (e, g) in fam.items():
    e2, g2 = app(*app(e, g, 1, not end_odd), 1, end_odd)       # two more ones keep the family with v -> 4v + c
    found = False
    for k in range(0, 4):
        w_ = 4 * v + k
        if sp.expand(e2 - fam[(end_odd, oddlen)][0].subs(v, w_)) == 0 and sp.expand(g2 - fam[(end_odd, oddlen)][1].subs(v, w_)) == 0:
            found = True
    check(found, f'ONES: family {(end_odd, oddlen)} is closed under two more ones')
# bases: empty (v = 0 of the even-length families) and one tier
check(fam[(True, 1)][0].subs(v, 0) == 1 and fam[(True, 1)][1].subs(v, 0) == 0, 'ONES: one odd tier')
check(fam[(False, 1)][0].subs(v, 0) == 0 and fam[(False, 1)][1].subs(v, 0) == 1, 'ONES: one even tier')
led.append(dict(id='CH-ONES', status='ANALYTIC_PROOF', what='segments of ones: the exact families Ev (2v, v), Eo (v, 2v + 1), Ov (v, 2v), Oo (2v + 1, v), by the two-tier step'))

# ---------------------------------------------------------------- PREFIX
# c_{i+1} = (n_i + 1) c_i + [i odd] - [i + 1 odd]; D = 2c - Pi: D_{i+1} = (n_i + 1) D_i + 2([i odd] - [i + 1 odd])
nn, Dd = sp.symbols('nn Dd', nonnegative=True)
for i_odd in (0, 1):
    Dn = (2 + nn) * (2 + Dd) + 2 * (i_odd - (1 - i_odd))      # D_i = 2 + Dd, n_i = 1 + nn: D_{i+1} >= 2
    check(nonneg(Dn - 2, (nn, Dd)), 'PREFIX: D >= 2 is kept')
check(nonneg((2 + nn) * nn + 2 * (1 - 0) - 2, (nn,)), 'PREFIX: D_2 = (n_1 + 1)(n_0 - 1) + 2 >= 2')
# ones: 3 c_{i+1} - 2 Pi_{i+1} = 2 (3 c_i - 2 Pi_i) + 3([i odd] - [i + 1 odd]) = (-1)^{i+1} from (-1)^i
for i_odd in (0, 1):
    sgn = -1 if i_odd else 1
    check(2 * sgn + 3 * (i_odd - (1 - i_odd)) == -sgn, 'PREFIX: ones, 3c = 2 Pi + (-1)^j')
led.append(dict(id='CH-PREFIX', status='ANALYTIC_PROOF',
                what='prefix: c_{i+1} = (n_i + 1) c_i + [i odd] - [i + 1 odd]; D_j = 2 c_j - Pi_j >= 0 (j = 1), >= 2 (j >= 2); ones: 3 c_j = 2 Pi_j + (-1)^j'))

# ---------------------------------------------------------------- REGRESS
nreg = 0
for mm in range(1, 5):
    for Ln in range(1, 8):
        for start in (0, 1):
            for ns in itertools.product(range(1, mm + 1), repeat=Ln):
                e, g = 0, 0
                for k, n_ in enumerate(ns):
                    e, g = app(e, g, n_, (start + k) % 2 == 1)
                end_odd = (start + Ln - 1) % 2 == 1
                if Ln >= 2:
                    a, b = (e, g) if end_odd else (g, e)
                    check(a >= 1 and b >= 2 and (2 * mm + 1) * b - a >= 1 and 2 * mm * a - b >= 0, f'REGRESS SEG {ns} {start}')
                if mm == 1:
                    vv = None
                    cand = fam[(end_odd, Ln % 2)]
                    sol = [w for w in range(0, 2 ** Ln) if cand[0].subs(v, w) == e and cand[1].subs(v, w) == g]
                    check(len(sol) == 1, f'REGRESS ONES {Ln} {start}')
                nreg += 1
for _ in range(1):
    for ns in itertools.chain.from_iterable(itertools.product(range(1, 5), repeat=k) for k in range(1, 7)):
        c_, Pi = 1, 1
        for i, n_ in enumerate(ns):
            c_, Pi = (n_ + 1) * c_ + (i % 2) - ((i + 1) % 2), Pi * (n_ + 1)
        jj = len(ns)
        X_ = 1
        for i, n_ in enumerate(ns):
            X_ = (n_ + 1) * X_ + (n_ if i % 2 else 0)
        dj = X_ - Pi + (jj % 2)
        check(c_ == Pi - dj, 'REGRESS PREFIX: c_j = Pi_j - d_j')
        check(2 * c_ - Pi >= (2 if jj >= 2 else ns[0] - 1), 'REGRESS PREFIX: D_j')
        if all(x == 1 for x in ns):
            check(3 * c_ == 2 * Pi + (-1) ** jj, 'REGRESS PREFIX: ones')
        nreg += 1
led.append(dict(id='CH-REGRESS', status='REGRESSION', what=f'{nreg} exhaustive cases (sizes <= 4, lengths <= 7)'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_charts.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
