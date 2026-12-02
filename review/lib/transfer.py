"""C2 (v2.7): the tier transfer of Theorem 25 (Lemma S52) derived from the kernel determinant by exterior algebra.

Network (Theorem 25): T tiers; tier t is an n_t-site chain T{t}_0 .. T{t}_{n_t}; every step of tier t has the kinase K,
for t >= 1 also the kinase top_{t-1} = T{t-1}_{n_{t-1}}, and the phosphatase P. K and P act on every tier.

Coordinates (derived, not assumed): law basis U_0 < ... < U_L < K < P (the family laws and the enzyme laws, L = T - 1);
row basis P_0 < ... < P_{L-1} < Q < z_K < z_P with P_t = z_{top_t} (the kernel row of the top form of tier t), Q = the
free coordinate of the last tier. ring_rows() computes the change of basis from the free coordinates of the General
Kernel Reduction Lemma, its determinant, and checks that every species of tier t has its law vector in
span{U_{t-1}, U_t, K, P} and its row vector in span{P_{t-1}, P_t (Q for t = L), z_K, z_P}.

Transfer theorem (notes/EXTERIOR_TRANSFER_THEOREM.md): with columns processed tier by tier, the state after tier t is
eta_t (x) xi_t in Lambda^j(A_t) (x) Lambda^j(B_t), A_t = span{U_t, K, P}, B_t = span{P_t, z_K, z_P}, j = 0..3 (20 states),
obtained from the previous state by wedging the tier's columns (law and row sides in the same order) and contracting
U_{t-1}, P_{t-1} (left interior product: they are the smallest elements of the local bases). The coefficient of
U_L ^ K ^ P (x) Q ^ z_K ^ z_P at the end is det(L X R~) in the ring bases.
"""
import itertools
import sympy as sp
from exact import check
from compose import Net, to_flint, gen


def theorem25(ns):
    T = len(ns)
    fam = {f'T{t}': [f'T{t}_{i}' for i in range(ns[t] + 1)] for t in range(T)}
    routes = []
    for t in range(T):
        for i in range(ns[t]):
            s, q = f'T{t}_{i}', f'T{t}_{i + 1}'
            routes.append(('K', s, q))
            if t >= 1:
                routes.append((f'T{t - 1}_{ns[t - 1]}', s, q))
            routes.append(('P', q, s))
    return Net(fam, routes)


def tier_of(net, ns, s):
    if s in ('K', 'P'):
        return None
    if ':' in s:
        s = s.split(':')[1]
    return int(s[1:].split('_')[0])


def ring_rows(net, ns, params=None):
    """law basis order, row basis order, R~ in ring coordinates (sympy), the sign/determinant constant eps with
    det(L X R~_free) = eps * det(L_ring X R~_ring), and the locality check"""
    T = len(ns); L = T - 1
    Rk = net.kernel()
    idx = net.idx
    free = net.free                                        # ['K', 'P', 'T0_0', ..., 'TL_0']
    # ring coordinates as rows over the free coordinates
    ring_names = [f'P{t}' for t in range(L)] + ['Q', 'zK', 'zP']
    vecs = [Rk.row(idx[f'T{t}_{ns[t]}']) for t in range(L)] + [Rk.row(idx[f'T{L}_0']), Rk.row(idx['K']), Rk.row(idx['P'])]
    A = sp.Matrix.vstack(*vecs)                            # y = A z_free
    detA = sp.expand(A.det())
    check(detA in (1, -1), 'the change to ring coordinates is unimodular')
    Rr = (Rk * A.inv()).applyfunc(sp.expand)
    if params:
        Rr = Rr.subs(params).applyfunc(sp.expand)
    law_names = [f'U{t}' for t in range(T)] + ['K', 'P']
    law_rows = [net.free.index(f'T{t}_0') for t in range(T)] + [net.free.index('K'), net.free.index('P')]
    Lr = net.L.extract(law_rows, list(range(net.N)))
    perm = sp.Matrix([[1 if law_rows[i] == j else 0 for j in range(net.k)] for i in range(net.k)])
    eps = perm.det() * detA                                # det(L X R~) = det(perm)^-1 det(Lr X Rr) det(A)
    # locality
    for s in net.species:
        t = tier_of(net, ns, s)
        if t is None:
            continue
        lawsup = {law_names[i] for i in range(net.k) if Lr[i, idx[s]] != 0}
        rowsup = {ring_names[j] for j in range(net.k) if Rr[idx[s], j] != 0}
        okL = {f'U{t - 1}', f'U{t}', 'K', 'P'}
        okR = {f'P{t - 1}', f'P{t}' if t < L else 'Q', 'zK', 'zP'}
        check(lawsup <= okL and rowsup <= okR, f'locality of {s}: laws {lawsup}, rows {rowsup}')
    return law_names, ring_names, Lr, Rr, eps


def _wedge(key, vec, nbasis):
    """key: sorted tuple of basis indices; vec: {index: coef}. Returns {newkey: (sign, coef)} for key ^ e_i"""
    out = []
    for i, c in vec.items():
        if i in key:
            continue
        pos = sum(1 for k in key if k > i)                 # e_i moved past the larger elements (key ^ e_i -> sorted)
        out.append((tuple(sorted(key + (i,))), (-1) ** pos, c))
    return out


def transfer_F(net, ns, ctx, subst=False, params=None, xvals=None, trace=None):
    """det(L X R~) (ring bases) by the tier transfer; columns of tier t: the species of tier t (forms, complexes whose
    substrate is in tier t); the K and P columns at tier 0 (unsubstituted) or split by term (substituted: u_K, u_P at
    tier 0, W * x_C at the tier of C); top_t: u-term at tier t, W * x_C terms at tier t + 1"""
    g = (lambda n: gen(ctx, n)) if xvals is None else (lambda n: ctx.from_dict({(0,) * len(ctx.names()): xvals[n]}))
    T = len(ns); L = T - 1
    law_names, ring_names, Lr, Rr, eps = ring_rows(net, ns, params)
    li = {n: i for i, n in enumerate(law_names)}          # global orders = list orders
    ri = {n: i for i, n in enumerate(ring_names)}
    zero = ctx.from_dict({}); one = ctx.from_dict({(0,) * len(ctx.names()): 1})
    lawvec = {s: {i: int(Lr[i, net.idx[s]]) for i in range(net.k) if Lr[i, net.idx[s]] != 0} for s in net.species}
    rowvec = {s: {j: to_flint(Rr[net.idx[s], j], ctx) for j in range(net.k) if Rr[net.idx[s], j] != 0} for s in net.species}
    enz = {c.split(':')[0] for c in net.cpl}
    cols = {t: [] for t in range(T)}                       # (law vector, row vector, term)
    for s in net.species:
        t = tier_of(net, ns, s)
        x = g(f'x_{s}')
        if not subst or s not in enz:
            cols[0 if t is None else t].append((lawvec[s], rowvec[s], x))
        else:
            cols[0 if t is None else t].append((lawvec[s], rowvec[s], g(f'u_{s}')))
            for c in net.cpl:
                if c.split(':')[0] == s:
                    cols[tier_of(net, ns, c)].append((lawvec[s], rowvec[s], g('W') * g(f'x_{c}')))
    state = {((), ()): one}
    for t in range(T):
        for lv, rv, term in cols[t]:
            new = dict(state)
            for (lk, rk), c in state.items():
                for nl, sl, cl in _wedge(lk, lv, net.k):
                    for nr, sr, cr in _wedge(rk, rv, net.k):
                        key = (nl, nr)
                        new[key] = new.get(key, zero) + c * (sl * sr * cl) * cr * term
            state = {k: v for k, v in new.items() if v != 0}
        if t >= 1:                                         # contract U_{t-1} and P_{t-1}: the smallest local elements
            u, p = li[f'U{t - 1}'], ri[f'P{t - 1}']
            state = {(lk[1:], rk[1:]): c for (lk, rk), c in state.items() if lk and rk and lk[0] == u and rk[0] == p}
        # the state space after tier t: Lambda^j{U_t, K, P} (x) Lambda^j{P_t or Q, z_K, z_P}
        A_t = {li[f'U{t}'], li['K'], li['P']}
        B_t = {ri[f'P{t}'] if t < L else ri['Q'], ri['zK'], ri['zP']}
        for lk, rk in state:
            check(len(lk) == len(rk) and set(lk) <= A_t and set(rk) <= B_t, f'tier {t}: state outside the 20 states')
        if trace is not None:                              # supports, in local names (U, K, P) x (Pt, zK, zP)
            ln = {li[f'U{t}']: 'U', li['K']: 'K', li['P']: 'P'}
            rn = {(ri[f'P{t}'] if t < L else ri['Q']): 'Pt', ri['zK']: 'zK', ri['zP']: 'zP'}
            trace.append(sorted((tuple(ln[i] for i in lk), tuple(rn[i] for i in rk)) for lk, rk in state))
    top = (tuple(li[n] for n in (f'U{L}', 'K', 'P')), tuple(ri[n] for n in ('Q', 'zK', 'zP')))
    # after tier L the prefix U_0..U_{L-1}, P_0..P_{L-1} has been contracted in order; states of lower degree at the end
    # are terms in which some law or row coordinate is never used: they contribute nothing to the determinant
    return state.get(top, zero), eps


def states():
    """the 20 basis states: (laws, rows) subsets of {U, K, P} and {Pt, zK, zP} of equal size"""
    out = []
    for j in range(4):
        for a in itertools.combinations(('U', 'K', 'P'), j):
            for b in itertools.combinations(('Pt', 'zK', 'zP'), j):
                out.append((a, b))
    return out


def direct_F(net, ns, ctx, subst=False, params=None, xvals=None):
    """det(L X R~) in the ring bases computed directly (fraction-free elimination), for the regression"""
    g = (lambda n: gen(ctx, n)) if xvals is None else (lambda n: ctx.from_dict({(0,) * len(ctx.names()): xvals[n]}))
    from compose import det_flint
    law_names, ring_names, Lr, Rr, eps = ring_rows(net, ns, params)
    enz = {c.split(':')[0] for c in net.cpl}
    zero = ctx.from_dict({})
    xs = []
    for s in net.species:
        if subst and s in enz:
            xs.append(g(f'u_{s}') + g('W') * sum((g(f'x_{c}') for c in net.cpl if c.split(':')[0] == s), zero))
        else:
            xs.append(g(f'x_{s}'))
    R = [[to_flint(Rr[i, j], ctx) for j in range(net.k)] for i in range(net.N)]
    G = [[sum((int(Lr[i, s]) * xs[s] * R[s][j] for s in range(net.N) if Lr[i, s] != 0), zero) for j in range(net.k)]
         for i in range(net.k)]
    return det_flint(G, ctx), eps
