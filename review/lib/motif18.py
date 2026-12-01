"""The 4 x 4 determinant of the shared-phosphatase motif (Theorem 18), written from the paper, not from code/.

Conservation laws (columns of L): E1, P, A (the upstream family, including K = A_top and the complexes that contain
an A form) and B.  Kernel coordinates (theta, delta, u_A, u_B) of ker(S K~), rows of R~ (main text, Section 2,
"Effective positions", and Section 4.6):
    E1 (1, 0, 0, 0);  P (1, -1, 0, 0);  free A at position a: (-1, a, 1, 0);  E1:A at p: (0, p, 1, 0);
    P:A at q: (0, q, 1, 0);  K = z_K = (-1, kappa, 1, 0);  delta2 = z_K - z_P;
    free B at b: -z_K + b delta2 + u_B;  K:B at g and P:B at h: g delta2 + u_B, h delta2 + u_B.
The loading bound replaces each free enzyme by u_E + W (sum of its complexes).  By Cauchy-Binet,
    det(L X R~) = sum over 4-sets S of species  det L[:, S] det R~[S, :] prod_{s in S} x_s,
so the coefficient of a concentration monomial involves only the species in it and the enzymes.
"""
import itertools
import sympy as sp

W, kappa = sp.symbols('W kappa')
TYPES = ['A', 'EA', 'PA', 'B', 'KB', 'PB']
POSNAME = {'A': 'a', 'EA': 'p', 'PA': 'q', 'B': 'b', 'KB': 'g', 'PB': 'h'}
CSVNAME = {'A': '[A]', 'EA': '[E1:A]', 'PA': '[P:A]', 'B': '[B]', 'KB': '[K:B]', 'PB': '[P:B]'}
# composition: which conserved units a species contains (E1, P, A family, B)
COMP = {'E1': (1, 0, 0, 0), 'P': (0, 1, 0, 0), 'K': (0, 0, 1, 0),
        'A': (0, 0, 1, 0), 'EA': (1, 0, 1, 0), 'PA': (0, 1, 1, 0), 'B': (0, 0, 0, 1), 'KB': (0, 0, 1, 1), 'PB': (0, 1, 0, 1)}
ENZYME_OF = {'EA': 'E1', 'PA': 'P', 'PB': 'P', 'KB': 'K'}
U = {'E1': 'u1', 'P': 'uP', 'K': 'uK'}
zK = sp.Matrix([[-1, kappa, 1, 0]]); zP = sp.Matrix([[1, -1, 0, 0]]); d2 = zK - zP; uB = sp.Matrix([[0, 0, 0, 1]])


def row(t, x=None):
    if t == 'E1': return sp.Matrix([[1, 0, 0, 0]])
    if t == 'P': return zP
    if t == 'K': return zK
    if t == 'A': return sp.Matrix([[-1, x, 1, 0]])
    if t in ('EA', 'PA'): return sp.Matrix([[0, x, 1, 0]])
    if t == 'B': return -zK + x * d2 + uB
    return x * d2 + uB          # KB, PB


def patterns():
    """All monomials of degree 4 up to relabelling: (exponents of u1, uP, uK; sorted tuple of (type, exponent))."""
    atoms = [(t, e) for t in TYPES for e in range(1, 5)]
    out = []
    def rec(rem, start, cur):
        if rem == 0:
            yield tuple(cur); return
        for i in range(start, len(atoms)):
            if atoms[i][1] <= rem:
                yield from rec(rem - atoms[i][1], i, cur + [atoms[i]])
    for eu in itertools.product(range(5), repeat=3):
        r = 4 - sum(eu)
        if r >= 0:
            out += [(eu, lab) for lab in rec(r, 0, [])]
    return out


def labelled(pat):
    """Variables of a pattern: list of (type, label, exponent, position symbol); labels 1, 2, ... per type."""
    eu, lab = pat
    cnt = {}; out = []
    for t, e in lab:
        cnt[t] = cnt.get(t, 0) + 1
        out.append((t, cnt[t], e, sp.Symbol(f'{POSNAME[t]}{cnt[t]}')))
    return out


def coefficient(pat):
    """Coefficient of the pattern's monomial in -det(L X R~) after the loading substitution (Cauchy-Binet)."""
    eu, lab = pat
    vs = labelled(pat)
    target = {('u', k): e for k, e in zip(('E1', 'P', 'K'), eu) if e}
    for t, l, e, _ in vs:
        target[(t, l)] = e
    species = [('v', i) for i in range(len(vs))] + [('E1',), ('P',), ('K',)]
    def comp(s): return COMP[vs[s[1]][0]] if s[0] == 'v' else COMP[s[0]]
    def rw(s): return row(vs[s[1]][0], vs[s[1]][3]) if s[0] == 'v' else row(s[0])
    total = sp.Integer(0)
    for S in itertools.combinations(species, 4):
        dL = sp.Matrix([comp(s) for s in S]).T.det()
        if dL == 0:
            continue
        dT = None
        enz = [s for s in S if s[0] != 'v']
        base = {}
        for s in S:
            if s[0] == 'v':
                key = (vs[s[1]][0], vs[s[1]][1]); base[key] = base.get(key, 0) + 1
        opts = []
        for e in enz:
            o = [(('u', e[0]), 0)] + [((vs[i][0], vs[i][1]), 1) for i in range(len(vs)) if ENZYME_OF.get(vs[i][0]) == e[0]]
            opts.append(o)
        for choice in itertools.product(*opts):
            got = dict(base); k = 0
            for key, w in choice:
                got[key] = got.get(key, 0) + 1; k += w
            if got == target:
                if dT is None:
                    dT = sp.Matrix.vstack(*[rw(s) for s in S]).det()
                total += dL * dT * W ** k
    return sp.expand(-total)
