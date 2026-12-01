"""Shared-enzyme motifs (Phase B extension, v2.6): definitions, and the vertex certificate with the loading weight W
kept symbolic, per flux-direction pattern. Uses the network code of compose.py (python-flint) and qsqrt.py.

General Kernel Reduction Lemma (review/notes/GENERAL_KERNEL_LEMMA.md): for every feed-forward network of reversible
two-step routes, with shared external enzymes allowed, (-1)^r e_r prod x = prod sigma prod D * det(L X R~(v, alpha)),
the realizable (v, alpha) form the product over steps of the step polytopes and the alpha cube, and every coefficient
is affine in each step's v-block and in each alpha. compose.check_factorization_flint checks the identity per network.
"""
import itertools
from fractions import Fraction
import numpy as np

from exact import check
from compose import Net, ring, names_of, gen, det_flint, to_flint
from qsqrt import QS, eval_poly

MOTIFS = {
    # Proposition 11: two single cycles sharing the phosphatase P
    'parallelP': dict(fam={'A': ['A', 'Ap'], 'C': ['C', 'Cp']},
                      routes=[('E1', 'A', 'Ap'), ('P', 'Ap', 'A'), ('E2', 'C', 'Cp'), ('P', 'Cp', 'C')]),
    # Proposition 11: two single cycles driven by the same upstream form Ap and sharing P
    'sibP': dict(fam={'A': ['A', 'Ap'], 'C': ['C', 'Cp'], 'D': ['D', 'Dp']},
                 routes=[('E1', 'A', 'Ap'), ('E2', 'Ap', 'A'), ('Ap', 'C', 'Cp'), ('P', 'Cp', 'C'), ('Ap', 'D', 'Dp'),
                         ('P', 'Dp', 'D')]),
    # Corollary 26: dual -> dual with a shared phosphatase (the MAPK module)
    'sharedPdd': dict(fam={'A': ['A', 'Ap', 'App'], 'B': ['B', 'Bp', 'Bpp']},
                      routes=[('E1', 'A', 'Ap'), ('E1', 'Ap', 'App'), ('P', 'App', 'Ap'), ('P', 'Ap', 'A'),
                              ('App', 'B', 'Bp'), ('App', 'Bp', 'Bpp'), ('P', 'Bpp', 'Bp'), ('P', 'Bp', 'B')]),
    # Proposition 16: 3-site -> single with a shared phosphatase
    'sharedP31': dict(fam={'A': ['A0', 'A1', 'A2', 'A3'], 'B': ['B', 'Bp']},
                      routes=[('E1', 'A0', 'A1'), ('E1', 'A1', 'A2'), ('E1', 'A2', 'A3'), ('P', 'A3', 'A2'), ('P', 'A2', 'A1'),
                              ('P', 'A1', 'A0'), ('A3', 'B', 'Bp'), ('P', 'Bp', 'B')]),
}


def network(name, clamped=()):
    m = MOTIFS[name]
    return Net(m['fam'], m['routes'], clamped)


def F_W(net, ctx):
    """det(L X R~) after x_E = u_E + W * (all complexes of E, in every family) for every enzyme species, W a variable"""
    Rk = net.kernel()
    R = [[to_flint(Rk[i, j], ctx) for j in range(net.k)] for i in range(net.N)]
    enz = {c.split(':')[0] for c in net.cpl} - set(net.clamped)
    W = gen(ctx, 'W'); zero = ctx.from_dict({})
    xs = []
    for s in net.species:
        if s in enz:
            xs.append(gen(ctx, f'u_{s}') + W * sum((gen(ctx, f'x_{c}') for c in net.cpl if c.split(':')[0] == s), zero))
        else:
            xs.append(gen(ctx, f'x_{s}'))
    G = [[sum((int(net.L[i, s]) * xs[s] * R[s][j] for s in range(net.N) if net.L[i, s] != 0), zero)
          for j in range(net.k)] for i in range(net.k)]
    return det_flint(G, ctx)


def coefficient_table(net, F, ctx):
    """{concentration monomial: {(v, alpha, W) exponent: int}} and the parameter names"""
    names = list(ctx.names())
    pn = [str(net.v[c]) for c in net.cpl if c in net.v] + [str(net.al[c]) for c in net.cpl] + ['W']
    ppos = [names.index(p) for p in pn]
    cpos = [i for i in range(len(names)) if i not in ppos]
    tab = {}
    for m, c in F.terms():
        tab.setdefault(tuple(m[i] for i in cpos), {})[tuple(m[i] for i in ppos)] = int(c)
    return tab, pn, [names[i] for i in cpos]


def multiaffine(net, tab):
    """degree <= 1 in each alpha and total degree <= 1 in the v's of each step, in every coefficient"""
    kin = [c for c in net.cpl if c in net.v]
    nv, na = len(kin), len(net.cpl)
    blocks = [[kin.index(c) for c in net.step_routes(st)[0]] for st in net.steps]
    for d in tab.values():
        for m in d:
            if any(m[nv + i] > 1 for i in range(na)) or any(sum(m[i] for i in b) > 1 for b in blocks):
                return False
    return True


def patterns(net):
    """flux-direction patterns: one sign per step (all routes of a single-kinase step carry the same net flux sign)"""
    return list(itertools.product((1, -1), repeat=len(net.steps)))


def box_vertices(net, pat):
    """vertices of the closed direction box: v in [0, 1] (forward) or [-1, 0] (reversed) for each single-kinase step"""
    per = []
    for st, s in zip(net.steps, pat):
        kin = net.step_routes(st)[0]
        check(len(kin) == 1, 'direction boxes for single-kinase steps')
        per.append((0, s))
    return list(itertools.product(*per))


def all_vertices(net):
    """vertices of the closure of the whole realizable set (no direction restriction): v in {-1, 1} per step"""
    from modkernel import step_vertices
    per = [step_vertices(len(net.step_routes(st)[0])) for st in net.steps]
    return [tuple(z for blk in combo for z in blk) for combo in itertools.product(*per)]


def values_in_W(net, tab, vpts):
    """for every coefficient and every point (v-vertex x alpha-cube vertex): the coefficient as an integer polynomial in W.
    Returns (array coefficients x points x W-degree, points)"""
    na = len(net.cpl)
    pts = [tuple(vv) + a for vv in vpts for a in itertools.product((0, 1), repeat=na)]
    pm = sorted({m[:-1] for d in tab.values() for m in d})
    degW = max(m[-1] for d in tab.values() for m in d)
    pidx = {m: i for i, m in enumerate(pm)}
    P = np.array(pts, dtype=float); E = np.array(pm, dtype=float)
    vals = np.ones((len(pm), len(pts)))
    for j in range(E.shape[1]):
        vals *= np.power(P[:, j][None, :], E[:, j][:, None])
    keys = list(tab)
    out = np.zeros((len(keys), len(pts), degW + 1))
    for w in range(degW + 1):
        C = np.zeros((len(keys), len(pm)))
        for i, k in enumerate(keys):
            for m, c in tab[k].items():
                if m[-1] == w:
                    C[i, pidx[m[:-1]]] = c
        check(np.abs(C).sum(axis=1).max() < 2 ** 50, 'exact in floating point')
        out[:, :, w] = C @ vals
    return np.rint(out).astype(np.int64), pts, keys          # exact: |values| < 2^50 (checked above)


def sign_at(poly, W):
    """exact sign of an integer polynomial in W (list by degree) at W rational or W in Q(sqrt d)"""
    if isinstance(W, QS):
        return eval_poly([int(c) for c in poly], W).sign()
    v = sum(int(c) * Fraction(W) ** k for k, c in enumerate(poly))
    return (v > 0) - (v < 0)


def _pow_qs(k, d=19, a=3, b=1):
    """(a + b sqrt d)^k = A_k + B_k sqrt d as integers"""
    A, B = 1, 0
    for _ in range(k):
        A, B = A * a + d * B * b, A * b + B * a
    return A, B


def exact_signs(vals, W):
    """signs (array over coefficients x points) of the integer polynomials vals[..., k] at W, exactly.
    W: int, Fraction, or QS(3, 1) = 3 + sqrt 19. int64 arithmetic when a bound shows it cannot overflow, Python
    integers otherwise; no floating point in any sign."""
    deg = vals.shape[-1] - 1
    M = int(np.abs(vals).max()) if vals.size else 0
    if isinstance(W, QS):
        check(W.d == 19 and W.a == 3 and W.b == 1, 'only W = 3 + sqrt 19 is implemented')
        pw = [_pow_qs(k) for k in range(deg + 1)]
        safe = M * sum(abs(a) + abs(b) for a, b in pw) < 2 ** 62
        V = vals if safe else vals.astype(object)
        A = sum(V[..., k] * pw[k][0] for k in range(deg + 1))
        B = sum(V[..., k] * pw[k][1] for k in range(deg + 1))
        sa = np.sign(A).astype(int) if safe else np.vectorize(lambda z: (z > 0) - (z < 0), otypes=[int])(A)
        sb = np.sign(B).astype(int) if safe else np.vectorize(lambda z: (z > 0) - (z < 0), otypes=[int])(B)
        out = np.where(sb == 0, sa, np.where((sa == 0) | (sa == sb), sb, 0))
        for idx in map(tuple, np.argwhere((sb != 0) & (sa != 0) & (sa != sb))):
            a, b = int(A[idx]), int(B[idx])                      # Python integers: a^2 - 19 b^2 exactly
            t = a * a - 19 * b * b
            out[idx] = (1 if a > 0 else -1) if t > 0 else ((1 if b > 0 else -1) if t < 0 else 0)
        return out
    W = Fraction(W)
    p, q = W.numerator, W.denominator
    w = [(p ** k) * (q ** (deg - k)) for k in range(deg + 1)]
    if M * sum(abs(x) for x in w) < 2 ** 62:
        S = sum(vals[..., k] * w[k] for k in range(deg + 1))       # q^deg * value: same sign
        return np.sign(S).astype(int)
    S = sum(vals[..., k].astype(object) * w[k] for k in range(deg + 1))
    return np.vectorize(lambda z: (z > 0) - (z < 0), otypes=[int])(S)


def certify_plan(net, tab, plan):
    """plan: [(label, v-vertices, W)]. Returns per label (points, number of negative minima, list of zero-minimum
    coefficient indices) using exact signs; all patterns share one evaluation of the coefficients"""
    allv = sorted({tuple(v) for _, vp, _ in plan for v in vp})
    vals, pts, keys = values_in_W(net, tab, allv)
    na = len(net.cpl)
    col = {}
    for j, p in enumerate(pts):
        col.setdefault(p[:len(p) - na], []).append(j)
    res = []
    for label, vp, W in plan:
        cols = [j for v in vp for j in col[tuple(v)]]
        sg = exact_signs(vals[:, cols, :], W)
        mins = sg.min(axis=1)
        res.append(dict(label=label, W=W, points=len(cols), negative=int((mins < 0).sum()),
                        zero=[int(i) for i in np.where(mins == 0)[0]]))
    return res, vals, pts, keys


def canonical(tab, pn, cn):
    """a canonical text of a coefficient table (for hashing): one line per (concentration monomial, parameter monomial)"""
    lines = []
    for cm in sorted(tab):
        mono = '*'.join(n if e == 1 else f'{n}^{e}' for n, e in zip(cn, cm) if e) or '1'
        for pm in sorted(tab[cm]):
            pmono = '*'.join(n if e == 1 else f'{n}^{e}' for n, e in zip(pn, pm) if e) or '1'
            lines.append(f'{mono}|{pmono}|{tab[cm][pm]}')
    return '\n'.join(lines)


def mono_name(cm, cn):
    return '*'.join(n if e == 1 else f'{n}^{e}' for n, e in zip(cn, cm) if e) or '1'


CASES = [  # (motif, clamped, rule): the statement certified
    ('parallelP', (), 'W = 1, every flux direction'),
    ('sibP', (), 'W = 1, every flux direction'),
    ('sharedPdd', (), 'W = 7, every flux direction (Theorem 18 safe side, cross-check)'),
    ('sharedPdd', ('E1',), 'W = 7, every flux direction, input kinase E1 clamped (Corollary 26)'),
    ('sharedP31', (), 'W = 7 on the 14 patterns whose three upstream steps are not all reversed; W = 3 + sqrt 19 on the 2 others'),
]


def plan_for(name, net):
    """the plan of a case: [(label, v-vertices, W)]"""
    if name in ('parallelP', 'sibP'):
        return [('all', all_vertices(net), 1)]
    if name == 'sharedPdd':
        return [('all', all_vertices(net), 7)]
    if name == 'sharedP31':
        up = [i for i, st in enumerate(net.steps) if st[0] == 'A']
        check(len(up) == 3, 'three upstream steps')
        return [(','.join(map(str, pat)), box_vertices(net, pat),
                 QS(3, 1) if all(pat[i] == -1 for i in up) else 7) for pat in patterns(net)]
    raise KeyError(name)
