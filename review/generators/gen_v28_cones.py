"""v2.8 (C3D) data: the cone generators of the vertex letters and exact certificates for every other letter.

    python3 review/generators/gen_v28_cones.py [first,mid,last]

Search only (scipy linprog, floating point): (1) at sample points (n, W) with W >= 2n - 1 a letter is extreme when it is not
a nonnegative combination of the others (one representative per ray at the point, the lowest ID); the generator set is the
union over the points; (2) for every other letter, the support of a nonnegative LP solution at a sample point. Exact
(sympy): the coefficients on that support solve V = sum c_i G_i over Q(n, W) (Cramer on independent rows, then every
entry checked); a support is accepted when every c_i, written with n = a + 1, W = s + 2a + 1, has numerator and
denominator with single-signed coefficients of the same sign and a denominator with a nonzero constant term.
Writes certificates/generator_cones.json (read by verifiers/verify_generator_cones.py, which repeats every exact step
without floating point) and research/GENERATOR_CONE_CERTIFICATES.json, CONE_COEFFICIENT_PATTERNS.json (summaries).
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import numpy as np, sympy as sp
from scipy.optimize import linprog
import letters as L

DB = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
SI = {L.sbits(s): i for i, s in enumerate(L.STATES)}
PTS = [(1, 1), (1, 3), (1, 50), (2, 3), (2, 7), (3, 5), (3, 40), (5, 9), (5, 200), (8, 15), (1, 1.5), (2, 3.2), (4, 7),
       (6, 11.5), (10, 19), (3, 1000), (20, 39.5)]
SUPPORT_PTS = [(3, 7.7), (1, 1), (1, 40), (5, 9.5), (8, 500), (2, 3), (1, 1.2), (12, 23.5)]
a, s = sp.symbols('a s')
DOM = {L.n: a + 1, L.W: s + 2 * a + 1}
CERT = os.path.join(R_, 'certificates', 'generator_cones.json')


def numvec(ent, nv, Wv):
    V = np.zeros((len(ent), 400))
    for k, e in enumerate(ent):
        for j, t in e:
            V[k, j] = sum(c * Wv ** x * nv ** y for x, y, c in t)
    return V


def extreme(V):
    X = V / np.linalg.norm(V, axis=1)[:, None]; keep = set()
    for k in range(len(X)):
        dup = [j for j in range(len(X)) if j != k and np.abs(X[j] - X[k]).max() < 1e-12]
        if any(j < k for j in dup):
            continue
        oth = [j for j in range(len(X)) if j != k and j not in dup]
        A = X[oth].T
        r = linprog(np.zeros(len(oth)), A_eq=A, b_eq=X[k], bounds=(0, None), method='highs')
        if not (r.status == 0 and np.abs(A @ r.x - X[k]).max() < 1e-9):
            keep.add(k)
    return keep


def single_sign(e):
    num, den = sp.fraction(sp.cancel(sp.together(e).subs(DOM)))
    pn, pd = sp.Poly(sp.expand(num), a, s), sp.Poly(sp.expand(den), a, s)
    sg = lambda P: 1 if all(c > 0 for c in P.coeffs()) else (-1 if all(c < 0 for c in P.coeffs()) else 0)
    if pd.coeff_monomial(1) == 0:
        return 0
    return sg(pn) * sg(pd)


def exact_solve(S, k, ent):
    idx = sorted(set(j for i in S + [k] for j, _ in ent[i]))
    col = lambda i: (lambda d: [d.get(j, 0) for j in idx])({j: L.terms_expr(t) for j, t in ent[i]})
    A = sp.Matrix([col(i) for i in S]).T; b = sp.Matrix(col(k))
    An = np.array(A.subs({L.n: 3, L.W: sp.Rational(77, 10)}).tolist(), dtype=float)
    sel = []
    for r in range(An.shape[0]):
        if np.linalg.matrix_rank(An[sel + [r]]) > len(sel):
            sel.append(r)
        if len(sel) == len(S):
            break
    if len(sel) < len(S):
        return None
    As, bs = A.extract(sel, list(range(len(S)))), b.extract(sel, [0])
    D = As.det()
    c = []
    for i in range(len(S)):
        Ai = As.copy(); Ai[:, i] = bs; c.append(sp.cancel(Ai.det() / D))
    if any(sp.cancel(sum(c[i] * A[r, i] for i in range(len(S))) - b[r]) != 0 for r in range(A.shape[0])):
        return None
    return c


def lp_support(G, k, ent, pts=SUPPORT_PTS, target=None):
    """search: supports of nonnegative LP solutions V_k (or the vector target) = sum c_i G_i at the support points"""
    for nv, Wv in pts:
        M = numvec([ent[i] for i in G], nv, Wv); v = numvec([ent[k]], nv, Wv)[0] if target is None else target(nv, Wv)
        sc = np.linalg.norm(M, axis=1); A = (M / sc[:, None]).T
        r = linprog(np.ones(len(G)), A_eq=A, b_eq=v, bounds=(0, None), method='highs')
        if r.status != 0 or np.abs(A @ r.x - v).max() > 1e-7 * max(1, np.abs(v).max()):
            continue
        yield [G[i] for i in range(len(G)) if r.x[i] > 1e-9]


def certificate(c):
    den = sp.lcm([sp.fraction(sp.factor(x))[1] for x in c])
    return den, [sp.expand(sp.cancel(x * den)) for x in c]


if __name__ == '__main__':
    TYPES = sys.argv[1].split(',') if len(sys.argv) > 1 else ['first', 'mid', 'last']
    out = json.load(open(CERT)) if os.path.exists(CERT) else dict(version='v2.8', types={})
    for typ in TYPES:
        t0 = time.time()
        rows = DB['types'][typ]
        ent = [[(SI[x] * 20 + SI[y], t) for x, y, t in r['entries']] for r in rows]
        G = set()
        for nv, Wv in PTS:
            G |= extreme(numvec(ent, nv, Wv))
            print(typ, 'point', nv, Wv, 'generators so far', len(G), f'{time.time() - t0:.0f}s', flush=True)
        G = sorted(G)
        certs = {}
        for k in range(len(rows)):
            if k in G:
                continue
            for S in lp_support(G, k, ent):
                c = exact_solve(S, k, ent)
                if c is None or any(single_sign(x) != 1 for x in c):
                    continue
                den, nums = certificate(c)
                certs[rows[k]['id']] = dict(support=[rows[i]['id'] for i in S], den=L.poly_terms(den), num=[L.poly_terms(x) for x in nums])
                break
            else:
                print(typ, rows[k]['id'], 'NO CERTIFICATE', flush=True)
        out['types'][typ] = dict(generators=[rows[i]['id'] for i in G], certificates=certs,
                                 sample_points=[list(p) for p in PTS], support_points=[list(p) for p in SUPPORT_PTS])
        print(typ, len(G), 'generators,', len(certs), 'certificates of', len(rows) - len(G), f'{time.time() - t0:.0f}s', flush=True)
        json.dump(out, open(CERT, 'w'), indent=1)
