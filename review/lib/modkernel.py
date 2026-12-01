"""Low-dimensional kernel determinants of the modules of Theorem 7 (Phase B, B1-B3).

A module is a list of routes (enzyme, S, Q): E + S <-> E:S <-> E + Q (two reversible reactions per route).
Kinase routes go up the chain of substrate forms, phosphatase routes down. Each step (S, Q) of the chain has its
own routes; clamped enzymes are chemostatted (not species, no law, z_E = 0).

For a route write sigma = f1 + b2 (= b1 + f2 at steady state), phi = f1 f2 / sigma, beta = b1 b2 / sigma,
alpha = f1 / sigma. Then (Section 2, Rank)
    z_{E:S} = z_E + alpha z_S + (1 - alpha) z_Q,
and the balance of a step S -> Q with kinase routes K and phosphatase routes P gives, with
    D = sum_K beta + sum_P phi  (= sum_K phi + sum_P beta at steady state),
    z_Q - z_S = sum_K v_K (z_K - z_P),   v_K = J_K / D,  J = phi - beta,
for a step with a single phosphatase route (all modules here). The free coordinates are z of the conserved enzymes
and of the first form. Everything is exact (sympy rationals); nothing reads code/.
"""
import itertools
from fractions import Fraction
import sympy as sp

from exact import check


MODULES = {
    '1site': [('K', 'C', 'Cp'), ('P', 'Cp', 'C')],
    '2site': [('K', 'C', 'Cp'), ('K', 'Cp', 'Cpp'), ('P', 'Cpp', 'Cp'), ('P', 'Cp', 'C')],
    '3site': [('K', 'C', 'Cp'), ('K', 'Cp', 'Cpp'), ('K', 'Cpp', 'Cppp'), ('P', 'Cppp', 'Cpp'), ('P', 'Cpp', 'Cp'),
              ('P', 'Cp', 'C')],
    'conv1': [('Ka', 'C', 'Cp'), ('Kb', 'C', 'Cp'), ('P', 'Cp', 'C')],
    'prime': [('Ka', 'C', 'Cp'), ('Kb', 'Cp', 'Cpp'), ('P', 'Cpp', 'Cp'), ('P', 'Cp', 'C')],
    'convdual': [('Ka', 'C', 'Cp'), ('Kb', 'C', 'Cp'), ('Ka', 'Cp', 'Cpp'), ('Kb', 'Cp', 'Cpp'), ('P', 'Cpp', 'Cp'),
                 ('P', 'Cp', 'C')],
}
# input modes certified for each module (clamped kinases); W: the loading bound 1/W of the certificate
MODES = {'1site': [(), ('K',)], '2site': [(), ('K',)], '3site': [(), ('K',)],
         'conv1': [(), ('Ka',), ('Kb',), ('Ka', 'Kb')], 'prime': [(), ('Ka',), ('Kb',), ('Ka', 'Kb')],
         'convdual': [(), ('Ka',), ('Kb',), ('Ka', 'Kb')]}
WEIGHT = {'1site': 1, '2site': 1, '3site': 2, 'conv1': 1, 'prime': 1, 'convdual': 1}


class Module:
    def __init__(self, name, clamped=()):
        self.name, self.clamped = name, tuple(clamped)
        self.routes = MODULES[name]
        forms = []
        for _, s, q in self.routes:
            for f in (s, q):
                if f not in forms:
                    forms.append(f)
        forms.sort(key=len)                       # the chain C, Cp, Cpp, ...
        self.forms = forms
        self.enzymes = sorted({e for e, _, _ in self.routes})
        self.free_enz = [e for e in self.enzymes if e not in self.clamped]
        self.cpl = [f'{e}:{s}' for e, s, _ in self.routes]
        check(len(set(self.cpl)) == len(self.cpl), 'one complex per route')
        self.species = self.free_enz + self.forms + self.cpl
        self.N = len(self.species)
        self.steps = [(self.forms[i], self.forms[i + 1]) for i in range(len(self.forms) - 1)]
        for e, s, q in self.routes:
            check((s, q) in self.steps or (q, s) in self.steps, f'route {e}: {s} -> {q} is a step of the chain')
        # reactions: route i -> 2i (E + S <-> E:S), 2i + 1 (E:S <-> E + Q); nu_plus, nu_minus as dicts
        self.rx = []
        for (e, s, q), c in zip(self.routes, self.cpl):
            self.rx.append(({e: 1, s: 1}, {c: 1}))
            self.rx.append(({c: 1}, {e: 1, q: 1}))
        idx = {s: i for i, s in enumerate(self.species)}
        self.idx = idx
        R = len(self.rx)
        S = sp.zeros(self.N, R)
        for j, (a, b) in enumerate(self.rx):
            for s, m in a.items():
                if s in idx: S[idx[s], j] -= m
            for s, m in b.items():
                if s in idx: S[idx[s], j] += m
        self.S = S
        # conservation laws: one per conserved enzyme, one for the substrate family
        L = []
        for e in self.free_enz:
            row = [0] * self.N; row[idx[e]] = 1
            for c in self.cpl:
                if c.split(':')[0] == e: row[idx[c]] = 1
            L.append(row)
        L.append([1 if (s in self.forms or s in self.cpl) else 0 for s in self.species])
        self.L = sp.Matrix(L)
        self.k = len(L)
        self.r = self.N - self.k
        self.free = self.free_enz + [self.forms[0]]          # free kernel coordinates
        self.dep = [s for s in self.species if s not in self.free]
        # symbols
        self.al = {c: sp.Symbol(f'alpha_{c}', positive=True) for c in self.cpl}
        self.v = {c: sp.Symbol(f'v_{c}') for (e, s, q), c in zip(self.routes, self.cpl) if self.is_kin(e, s, q)}
        self.x = {s: sp.Symbol(f'x_{s}', positive=True) for s in self.species}

    def is_kin(self, e, s, q):
        return self.forms.index(q) == self.forms.index(s) + 1

    def step_routes(self, st):
        kin = [c for (e, s, q), c in zip(self.routes, self.cpl) if (s, q) == st]
        pho = [c for (e, s, q), c in zip(self.routes, self.cpl) if (q, s) == st]
        return kin, pho

    # ---- one-way fluxes at a steady state, polynomial parametrization ----
    def rates(self):
        """f1, b1, f2, b2 of every route at a steady state: free symbols f1, b2, f2 per route; b1 = f1 + b2 - f2
        (the complex is at steady state); for the phosphatase route of each step f2 = b2 + sum_K (f2_K - b2_K)
        (the step is balanced: J_P = sum_K J_K, J = f2 - b2). Also sigma, alpha, phi, beta, J."""
        F1 = {c: sp.Symbol(f'f1_{c}', positive=True) for c in self.cpl}
        B2 = {c: sp.Symbol(f'b2_{c}', positive=True) for c in self.cpl}
        F2 = {c: sp.Symbol(f'f2_{c}', positive=True) for c in self.cpl}
        for st in self.steps:
            kin, pho = self.step_routes(st)
            check(len(pho) == 1, 'one phosphatase route per step')
            F2[pho[0]] = B2[pho[0]] + sum(F2[c] - B2[c] for c in kin)
        out = {}
        for c in self.cpl:
            f1, b2, f2 = F1[c], B2[c], F2[c]
            b1 = f1 + b2 - f2
            sig = f1 + b2
            out[c] = dict(f1=f1, b1=b1, f2=f2, b2=b2, sigma=sig, alpha=f1 / sig, phi=f1 * f2 / sig,
                          beta=b1 * b2 / sig, J=f2 - b2)
        return out

    def D_of_step(self, st, fl):
        kin, pho = self.step_routes(st)
        return sum(fl[c]['beta'] for c in kin) + sum(fl[c]['phi'] for c in pho)

    def v_in_rates(self, fl):
        out = {}
        for st in self.steps:
            D = self.D_of_step(st, fl)
            for c in self.step_routes(st)[0]:
                out[self.v[c]] = fl[c]['J'] / D
        for c in self.cpl:
            out[self.al[c]] = fl[c]['alpha']
        return out

    def Ktilde(self, fl):
        """K~ = F nu+^T - B nu-^T (reactions x species), fl: route -> fluxes"""
        K = sp.zeros(len(self.rx), self.N)
        for i, c in enumerate(self.cpl):
            for j, (fk, bk) in ((2 * i, ('f1', 'b1')), (2 * i + 1, ('f2', 'b2'))):
                a, b = self.rx[j]
                for s, m in a.items():
                    if s in self.idx: K[j, self.idx[s]] += fl[c][fk] * m
                for s, m in b.items():
                    if s in self.idx: K[j, self.idx[s]] -= fl[c][bk] * m
        return K

    # ---- kernel rows in (v, alpha) ----
    def kernel(self, v=None, al=None):
        v = self.v if v is None else v
        al = self.al if al is None else al
        k = self.k
        rows = {}
        for i, s in enumerate(self.free):
            e = [0] * k; e[i] = 1; rows[s] = sp.Matrix([e])
        zero = sp.zeros(1, k)
        def enz(e):
            return rows[e] if e in rows else zero
        for st in self.steps:
            kin, pho = self.step_routes(st)
            P = pho[0].split(':')[0]
            rows[st[1]] = rows[st[0]] + sum((v[c] * (enz(c.split(':')[0]) - enz(P)) for c in kin), zero)
        for (e, s, q), c in zip(self.routes, self.cpl):
            rows[c] = enz(e) + al[c] * rows[s] + (1 - al[c]) * rows[q]
        return sp.Matrix.vstack(*[rows[s] for s in self.species])

    def kernel_det(self, x=None):
        x = self.x if x is None else x
        Rk = self.kernel()
        X = sp.diag(*[x[s] for s in self.species])
        return sp.expand((self.L * X * Rk).det(method='berkowitz'))


def ratnum(z):
    return Fraction(int(z.p), int(z.q))


def hexagon():
    return [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def step_vertices(m):
    """vertices of the closure of the realizable set of (v_K) for a step with m kinase routes"""
    if m == 1:
        return [(-1,), (1,)]
    if m == 2:
        return hexagon()
    raise ValueError(m)


def realize_step(vs, eps=Fraction(1, 10**6)):
    """an exact positive (phi, beta) per kinase route and (phi_P, beta_P) with v_K = J_K/D, D = 1, for v in the open
    polytope (|v_K| < 1, |sum v| < 1); returns None if v is not in it"""
    vs = [Fraction(z) for z in vs]
    vp = sum(vs)
    s = sum(max(-z, 0) for z in vs) + max(vp, 0)
    if not (all(abs(z) < 1 for z in vs) and abs(vp) < 1 and s < 1):
        return None
    e = (1 - s) / (len(vs) + 1)
    kin = [(max(z, 0) + e, max(-z, 0) + e) for z in vs]
    pho = (max(vp, 0) + e, max(-vp, 0) + e)
    return kin, pho


def kernel_polynomial(M, W):
    """F = det(L X R~(v, alpha)) after the loading substitution x_E = u_E + W sum_C x_{E:C} for every conserved
    enzyme, as {concentration monomial (exponent tuple over M.cvars): {(v, alpha) exponent tuple: int}}"""
    u = {e: sp.Symbol(f'u_{e}', positive=True) for e in M.free_enz}
    W = sp.Rational(W)
    sub = {M.x[e]: u[e] + W * sum(M.x[c] for c in M.cpl if c.split(':')[0] == e) for e in M.free_enz}
    F = sp.expand(M.kernel_det().subs(sub))
    M.cvars = [u[e] for e in M.free_enz] + [M.x[s] for s in M.forms + M.cpl]
    M.pvars = [M.v[c] for c in M.cpl if c in M.v] + [M.al[c] for c in M.cpl]
    P = sp.Poly(F, *M.cvars)
    out = {}
    for mono, coef in P.terms():
        q = sp.Poly(coef, *M.pvars)
        d = {}
        for pm, pc in q.terms():
            check(pc.is_Rational, 'rational coefficients')
            d[pm] = int(pc) if pc.is_Integer else Fraction(int(pc.p), int(pc.q))
        out[mono] = d
    return out


def multiaffine_ok(M, coeffs):
    """degree <= 1 in each alpha and total degree <= 1 in the v's of each step, for every coefficient"""
    npv = len(M.pvars)
    vpos = {c: i for i, c in enumerate([c for c in M.cpl if c in M.v])}
    nv = len(vpos)
    blocks = [[vpos[c] for c in M.step_routes(st)[0]] for st in M.steps]
    for d in coeffs.values():
        for pm in d:
            if any(pm[i] > 1 for i in range(nv, npv)):
                return False
            if any(sum(pm[i] for i in b) > 1 for b in blocks):
                return False
    return True


def vertices(M):
    """the vertices of the closure of the realizable set of (v, alpha): per step the polytope of its v's, times
    the cube of the alphas"""
    nv = len([c for c in M.cpl if c in M.v])
    vpos = {c: i for i, c in enumerate([c for c in M.cpl if c in M.v])}
    per_step = []
    for st in M.steps:
        kin = M.step_routes(st)[0]
        per_step.append([(kin, vt) for vt in step_vertices(len(kin))])
    out = []
    for combo in itertools.product(*per_step):
        vv = [0] * nv
        for kin, vt in combo:
            for c, z in zip(kin, vt):
                vv[vpos[c]] = z
        for a in itertools.product((0, 1), repeat=len(M.cpl)):
            out.append(tuple(vv) + a)
    return out


def evaluate(d, pt):
    s = 0
    for pm, pc in d.items():
        t = pc
        for e, z in zip(pm, pt):
            if e:
                t *= z ** e
        s += t
    return s


def poly_str(d, names):
    terms = []
    for pm, pc in sorted(d.items()):
        mon = '*'.join(n if e == 1 else f'{n}^{e}' for n, e in zip(names, pm) if e)
        terms.append(f'{pc}' + (f'*{mon}' if mon else ''))
    return ' + '.join(terms).replace('+ -', '- ') or '0'


def rank_one_structure(M):
    """R~ = A0 + sum over steps of c_step (sum_K v_K (e_K - e_P))^T, with A0 = R~ at v = 0: returns A0 and the
    vectors c_step, after checking the derivative of R~ in each v_K of a step is c_step (e_K - e_P)^T"""
    Rk = M.kernel()
    zero = {M.v[c]: 0 for c in M.v}
    A0 = Rk.subs(zero)
    out = []
    idx = {s: i for i, s in enumerate(M.free)}
    for st in M.steps:
        kin, pho = M.step_routes(st)
        P = pho[0].split(':')[0]
        cvec = None
        for c in kin:
            Dv = Rk.diff(M.v[c])
            E = c.split(':')[0]
            dirn = sp.zeros(1, M.k)
            if E in idx: dirn[idx[E]] += 1
            if P in idx: dirn[idx[P]] -= 1
            col = None
            for j in range(M.k):
                if dirn[j] != 0:
                    col = Dv[:, j] / dirn[j]; break
            if col is None:            # both enzymes clamped: the step's v does not enter the kernel
                check(Dv.is_zero_matrix, 'no v-dependence when both enzymes of the route are clamped')
                continue
            check((Dv - col * dirn).applyfunc(sp.expand).is_zero_matrix, f'rank one in v_{c}')
            if cvec is None:
                cvec = col
            check((col - cvec).applyfunc(sp.expand).is_zero_matrix, f'one vector c for step {st}')
        out.append((st, cvec))
    lin = A0
    for (st, cvec) in out:
        kin, pho = M.step_routes(st)
        P = pho[0].split(':')[0]
        if cvec is None:
            continue
        w = sp.zeros(1, M.k)
        for c in kin:
            E = c.split(':')[0]
            if E in idx: w[idx[E]] += M.v[c]
            if P in idx: w[idx[P]] -= M.v[c]
        lin = lin + cvec * w
    check((Rk - lin).applyfunc(sp.expand).is_zero_matrix, 'R~ = A0 + sum of the step updates')
    return A0, out


def realizability_checks(m, t=Fraction(999999, 1000000)):
    """B2, constructive side: for every vertex of the closed polytope of a step with m kinase routes, the point
    t * vertex is realized exactly by positive (phi, beta) with D = 1; the polytope bound itself is analytic
    (|J_K| <= phi_K or beta_K < D; |J_P| < D). Returns the number of points realized."""
    n = 0
    for vt in step_vertices(m):
        pt = [t * z for z in vt]
        sol = realize_step(pt)
        check(sol is not None, f'{pt} realizable')
        kin, (fP, bP) = sol
        check(all(a > 0 and b > 0 for a, b in kin) and fP > 0 and bP > 0, 'positive one-way fluxes')
        D = sum(b for _, b in kin) + fP
        check(D == 1 and D == sum(a for a, _ in kin) + bP, 'D = 1 from both sides')
        check([a - b for a, b in kin] == pt and fP - bP == sum(pt), 'v = J / D and the step is balanced')
        n += 1
    # points just outside the closed polytope are refused by the construction
    for vt in step_vertices(m):
        check(realize_step([Fraction(1000001, 1000000) * z for z in vt]) is None, 'outside points refused')
    return n


def as_expr(M, co):
    e = 0
    for m, d in co.items():
        mono = sp.Mul(*[v ** k for v, k in zip(M.cvars, m)])
        e += mono * sum(sp.Rational(c) * sp.Mul(*[p ** k for p, k in zip(M.pvars, pm)]) for pm, c in d.items())
    return e


def relabel_image(MA, coA, MB, coB, swap):
    """True if the polynomial of MA becomes that of MB when every enzyme name is renamed by swap"""
    ren = lambda n: '_'.join(':'.join(swap.get(p, p) for p in part.split(':')) for part in n.split('_'))
    symB = {str(s): s for s in MB.cvars + MB.pvars}
    rep = {s: symB[ren(str(s))] for s in MA.cvars + MA.pvars}
    return sp.expand(as_expr(MA, coA).xreplace(rep) - as_expr(MB, coB)) == 0
