"""Regression test (not a proof): the universal formulas of Theorem 18 against the full determinant of small networks.

For the sizes (n_up, n_down) = (1,1), (2,1), (1,2), (2,2) and random rational one-way fluxes with mixed directions,
this builds the network from its reactions, the matrix N = S diag(one-way fluxes) Y^T (so that J X = N), an exact
basis R of ker N, and -det(L X R) with the loading substitution, as a polynomial in the concentrations.  The
positions are computed from the flux ratios by the formulas of Section 2 (Delta, p - s, q - s), and every
coefficient must equal one common constant times the universal formula (review/lib/motif18.py) at those positions;
monomials with a zero formula must have a zero coefficient.  Agreement at these sizes does not prove the formulas
for all sizes (that is verify_theorem18.py with the analytic universality argument); it tests the kernel rows that
the formulas assume.  Usage: python3 verifiers/regress_theorem18_small.py   (from review/)
"""
import itertools, os, random, sys
from fractions import Fraction as Q
import sympy as sp

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
from exact import check
import motif18 as M18

W = M18.W


def network(nu, nd):
    """Species and reactions (reactants, products) of the motif, one-way reactions in pairs (forward, backward)."""
    A = [f'A{i}' for i in range(nu + 1)]; B = [f'B{j}' for j in range(nd + 1)]
    K = A[-1]
    sp_ = A + B + ['E1', 'P'] + [f'E1:A{i}' for i in range(nu)] + [f'P:A{i}' for i in range(1, nu + 1)] \
        + [f'K:B{j}' for j in range(nd)] + [f'P:B{j}' for j in range(1, nd + 1)]
    rungs = []     # per rung: list of the four reversible steps (reactants, products), in the cycle direction
    for i in range(nu):
        rungs.append(('up', i, [(['E1', A[i]], [f'E1:A{i}']), ([f'E1:A{i}'], ['E1', A[i + 1]]),
                                ([A[i + 1], 'P'], [f'P:A{i + 1}']), ([f'P:A{i + 1}'], ['P', A[i]])]))
    for j in range(nd):
        rungs.append(('dn', j, [([K, B[j]], [f'K:B{j}']), ([f'K:B{j}'], [K, B[j + 1]]),
                                ([B[j + 1], 'P'], [f'P:B{j + 1}']), ([f'P:B{j + 1}'], ['P', B[j]])]))
    return sp_, rungs


def positions(rungs, G):
    """Positions from the flux ratios Gamma = f/b of the four steps of each rung (Section 2), s_0 = 0 on each chain."""
    pos = {}
    for chain, first in (('up', 'A'), ('dn', 'B')):
        s = Q(0); pos[f'{first}0'] = s
        for (c, i, _), g in zip(rungs, G):
            if c != chain: continue
            g1, g2, g3, g4 = g; ge, gf = g1 * g2, g3 * g4
            y = (gf - 1) / (ge * gf - 1); d = (ge - 1) * (gf - 1) / (ge * gf - 1)
            cpx = 'E1:A' if chain == 'up' else 'K:B'; pc = 'P:A' if chain == 'up' else 'P:B'
            pos[f'{cpx}{i}'] = s + (g1 - 1) * y
            pos[f'{pc}{i + 1}'] = s + g3 * (ge * y - 1) - y
            s = s + d; pos[f'{first}{i + 1}'] = s
    return pos


def build(nu, nd, seed):
    rng = random.Random(seed)
    names, rungs = network(nu, nd)
    ix = {s: i for i, s in enumerate(names)}
    G = []; cols = []; rate = []
    for c, i, steps in rungs:
        j = Q(rng.choice([1, -1]) * rng.randint(1, 5), rng.randint(1, 3))
        g = []
        for re, pr in steps:
            b = Q(rng.randint(1, 9), rng.randint(1, 4)) + (abs(j) if j < 0 else 0)
            f = b + j
            g.append(f / b)
            for reac, prod, v in ((re, pr, f), (pr, re, b)):
                col = [0] * len(names)
                for s_ in reac: col[ix[s_]] -= 1
                for s_ in prod: col[ix[s_]] += 1
                cols.append(col); rate.append((reac, v))
        G.append(g)
    Nn = len(names)
    S = sp.Matrix(cols).T
    # J X = S diag(v) Y^T: column of species s gets v_r for every reaction r with s among its reactants
    YT = sp.zeros(len(rate), Nn)
    for r, (reac, v) in enumerate(rate):
        for s_ in reac: YT[r, ix[s_]] += sp.Rational(v.numerator, v.denominator)
    Nmat = S * YT
    R = sp.Matrix.hstack(*Nmat.nullspace())
    check(R.shape[1] == 4, f'kernel dimension {R.shape[1]}')
    L = sp.zeros(4, Nn)
    for s_, i in ix.items():
        v = [0, 0, 0, 0]
        if 'E1' in s_: v[0] += 1
        if s_ == 'P' or s_.startswith('P:'): v[1] += 1
        if s_.startswith('A') or s_.startswith('E1:A') or s_.startswith('P:A') or s_.startswith('K:'): v[2] += 1
        if 'B' in s_: v[3] += 1
        L[:, i] = sp.Matrix(v)
    check((L * S).is_zero_matrix, 'L is not a set of conservation laws')
    x = {s_: sp.Symbol('x_' + s_.replace(':', '_')) for s_ in names}
    u = {'E1': sp.Symbol('u1'), 'P': sp.Symbol('uP'), 'K': sp.Symbol('uK')}
    Kname = f'A{nu}'
    X = sp.diag(*[x[s_] for s_ in names])
    D = -(L * X * R).det(method='berkowitz')
    sub = {x['E1']: u['E1'] + W * sum(x[s_] for s_ in names if s_.startswith('E1:')),
           x['P']: u['P'] + W * sum(x[s_] for s_ in names if s_.startswith('P:')),
           x[Kname]: u['K'] + W * sum(x[s_] for s_ in names if s_.startswith('K:'))}
    D = sp.expand(D.subs(sub, simultaneous=True))
    gens = [u['E1'], u['P'], u['K']] + [x[s_] for s_ in names if s_ not in ('E1', 'P', Kname)]
    poly = sp.Poly(D, *gens)
    pos = positions(rungs, G)
    kappa_v = pos[Kname]
    typ = lambda s_: ('EA' if s_.startswith('E1:') else 'PA' if s_.startswith('P:A') else 'KB' if s_.startswith('K:')
                      else 'PB' if s_.startswith('P:B') else 'A' if s_.startswith('A') else 'B')
    ratio = None; nmono = 0
    # every monomial of degree 4 in gens that the species allow
    found = dict(zip(poly.monoms(), poly.coeffs()))
    allmon = set(found)
    cache = {}
    for mono in itertools.combinations_with_replacement(range(len(gens)), 4):
        e = [0] * len(gens)
        for k in mono: e[k] += 1
        e = tuple(e)
        eu = tuple(e[:3])
        lab = []; posv = []
        for k in range(3, len(gens)):
            if e[k]:
                s_ = [s for s in names if x[s] == gens[k]][0]
                lab.append((typ(s_), e[k], pos[s_]))
        lab.sort(key=lambda z: (M18.TYPES.index(z[0]), z[1]))
        pat = (eu, tuple((tp, ee) for tp, ee, _ in lab))
        if pat not in cache:
            cache[pat] = M18.coefficient(pat)
        f = cache[pat]
        vs = M18.labelled(pat)
        val = f.subs({sym: sp.Rational(pv.numerator, pv.denominator) for (_, _, _, sym), (_, _, pv) in zip(vs, lab)}).subs(M18.kappa, sp.Rational(kappa_v.numerator, kappa_v.denominator))
        got = found.get(e, 0)
        val = sp.expand(val)
        if val == 0:
            check(sp.expand(got) == 0, f'({nu},{nd}) seed {seed}: monomial {e} has a coefficient but its formula is 0')
            continue
        r = sp.simplify(got / val)
        check(r.free_symbols == set(), f'({nu},{nd}): ratio depends on W: {r}')
        if ratio is None: ratio = r
        check(r == ratio, f'({nu},{nd}) seed {seed}: coefficient ratio {r} differs from {ratio} at monomial {e}')
        nmono += 1
        allmon.discard(e)
    check(not any(sp.expand(found[e]) != 0 for e in allmon), f'({nu},{nd}): monomials outside the patterns')
    return nmono, ratio


def main():
    tot = 0
    for (nu, nd), seed in itertools.product([(1, 1), (2, 1), (1, 2), (2, 2)], range(2)):
        k, r = build(nu, nd, 100 * nu + 10 * nd + seed)
        tot += k
        print(f'  sizes ({nu},{nd}) seed {seed}: {k} monomials agree (common factor {r})', flush=True)
    print(f'REGRESSION PASSED: {tot} monomial coefficients of full determinants equal the universal formulas at the positions of Section 2')


if __name__ == '__main__':
    main()
