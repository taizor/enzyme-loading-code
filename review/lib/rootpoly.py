"""C1 (v2.7): the effective-flux polytope of a step is the root polytope of type A.

For a step with m routes put q_R = v_R for a kinase route and q_R = -v_R for a phosphatase route. The closure of the
realizable set is P_m = {q : sum q = 0, sum |q| <= 2} = conv{e_i - e_j : i != j} (review/notes/ROOT_POLYTOPE_LEMMA.md).
This module enumerates vertices of such polytopes exactly (Fractions), for the checks of verify_phaseC.py.
"""
import itertools
from fractions import Fraction


def _solve(A, b):
    """exact solution of a square system, or None if singular"""
    n = len(A)
    M = [[Fraction(x) for x in row] + [Fraction(y)] for row, y in zip(A, b)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return tuple(M[r][n] / M[r][r] for r in range(n))


def vertices(m, signs=None):
    """vertices of {q in R^m : sum q = 0, sum s.q <= 2 for all s in {-1,1}^m, and q_i * signs_i >= 0 where signs_i != 0}"""
    ineq = [(list(s), 2) for s in itertools.product((-1, 1), repeat=m)]
    if signs:
        ineq += [([-signs[i] if k == i else 0 for k in range(m)], 0) for i in range(m) if signs[i]]
    eq = ([1] * m, 0)
    out = set()
    for act in itertools.combinations(ineq, m - 1):
        x = _solve([eq[0]] + [a for a, _ in act], [eq[1]] + [b for _, b in act])
        if x is None:
            continue
        if all(sum(a * xi for a, xi in zip(A, x)) <= b for A, b in ineq):
            out.add(x)
    return out


def roots(m):
    return {tuple(Fraction((k == i) - (k == j)) for k in range(m)) for i in range(m) for j in range(m) if i != j}


def restricted_roots(m, signs):
    """generators of P_m intersected with the sign conditions (0 = unrestricted): 0 and e_i - e_j with q_i > 0 allowed
    and q_j < 0 allowed. Their convex hull is the restricted polytope (weak sign conditions); 0 is a vertex of it iff at
    most one route is sign-unrestricted (G0-2, v2.8)."""
    pos = [i for i in range(m) if signs[i] >= 0]
    neg = [j for j in range(m) if signs[j] <= 0]
    out = {tuple(Fraction(0) for _ in range(m))} if any(signs) else set()
    out |= {tuple(Fraction((k == i) - (k == j)) for k in range(m)) for i in pos for j in neg if i != j}
    return out


def transport(q):
    """an exact convex decomposition q = sum_ij pi_ij (e_i - e_j) + (1 - s) * 0, pi >= 0, sum pi = s <= 1"""
    pos = [max(z, 0) for z in q]; neg = [max(-z, 0) for z in q]
    s = sum(pos)
    if s == 0:
        return {}, Fraction(0)
    return {(i, j): pos[i] * neg[j] / s for i in range(len(q)) for j in range(len(q)) if pos[i] and neg[j]}, s


def inside(q, signs=None):
    return sum(q) == 0 and sum(abs(z) for z in q) <= 2 and all(not signs or s_ == 0 or s_ * z >= 0 for z, s_ in zip(q, signs))


def zero_is_vertex(signs):
    """G0-2 (v2.8): 0 is a vertex of the weakly sign-restricted P_m iff at most one route is unrestricted"""
    return sum(1 for z in signs if z == 0) <= 1
