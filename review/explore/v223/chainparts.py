"""(explore, v2.23; not used by a verifier) Theorem S88 (the class rising at L - 1): the full-support chain bound for h_{L-2} in a mixed-sign direction
(notes/S88.md). h_t(d) = max over the letters l on tier t of d.v_l + |g_l| h_{t-1}(sign(g_l) d) (Lemma S64 at level 1),
exactly. Unrolling only the chain carriers (ratio -(n + 1)) and bounding every other term by the sided bounds of h_{t-1}
(PREM-SIDED) gives h_t(d) <= max over the stop tier tau of
    C_tau = Lambda S_tau + sum over tau < s <= t of n_s pr(s + 1, t) c_s,
with c_s = max over the chain carriers v of d_s.v, d_s = (-1)^{t-s} d, S_0 = h_0(d_0) (first letters, exact) and
S_tau = max over the other letters of d_tau.v + |g| (sided bound of h_{tau-1}(sign(g) d_tau)).
"""
import sympy as sp


def letter_table(SL, n):
    """distinct (g, a, b) of the single middle letters, split into chain carriers (g = -(n + 1)) and the others"""
    chain, other = set(), set()
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        key = (sp.expand(g), sp.expand(a_), sp.expand(b_))
        (chain if sp.expand(key[0] + n + 1) == 0 else other).add(key)
    return sorted(chain, key=str), sorted(other, key=str)


def _ge(p, q, n):
    """p >= q for every integer n >= 1 (coefficient test in n - 1)"""
    u = sp.Symbol('u_', nonnegative=True)
    e = sp.expand((p - q).subs(n, 1 + u))
    return e == 0 or all(c >= 0 for c in sp.Poly(e, u).coeffs())


def prune(cands, s1, s2, n):
    """the candidates (g, a, b) that are not dominated for a direction with signs (s1, s2) (s_i = +1: component >= 0):
    (g', v') dominates (g, v) if g' = g, s1 a' >= s1 a and s2 b' >= s2 b for every n >= 1"""
    keep = []
    for k, (g, a_, b_) in enumerate(cands):
        dom = False
        for j, (g2, a2, b2) in enumerate(cands):
            if j == k or sp.expand(g2 - g) != 0:
                continue
            if _ge(s1 * a2, s1 * a_, n) and _ge(s2 * b2, s2 * b_, n) and (j < k or not (_ge(s1 * a_, s1 * a2, n) and _ge(s2 * b_, s2 * b2, n))):
                dom = True
                break
        if not dom:
            keep.append((g, a_, b_))
    return keep


def chain_value(chain, s1, s2, n):
    """the chain carrier value max over v of d.v for a direction with signs (s1, s2), as (coefficient of |d_1|, of |d_2|)"""
    best = None
    for g, a_, b_ in chain:
        val = (s1 * a_, s2 * b_)
        if best is None:
            best = val
        elif _ge(val[0], best[0], n) and _ge(val[1], best[1], n):
            best = val
        elif not (_ge(best[0], val[0], n) and _ge(best[1], val[1], n)):
            return None
    return best


def sided(M, m, X, Z, larger):
    """mixed-sign sided bound of h at a tier with coefficients X, Z (PREM-SIDED)"""
    return X * M + Z * m if larger else (X - 1) * M + (Z + 1) * m
