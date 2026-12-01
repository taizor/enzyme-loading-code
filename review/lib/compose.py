"""Kernel determinants of composed networks (Phase B, B5): several substrate families, kinases that are forms of
upstream families, external enzymes that may be clamped. Same conventions as modkernel.py.

A network is given by families {name: [forms in chain order]} and routes (enzyme, S, Q). An enzyme is an external
name or a form of an upstream family. Laws: one per conserved external enzyme (it and its complexes) and one per
family (its forms, the complexes in which a form of it is the substrate, and the complexes in which a form of it is
the enzyme). Free kernel coordinates: conserved external enzymes and the first form of every family.
"""
import itertools
from fractions import Fraction
import sympy as sp

from exact import check
from modkernel import step_vertices


class Net:
    def __init__(self, families, routes, clamped=()):
        self.families, self.routes, self.clamped = families, routes, tuple(clamped)
        self.form_of = {f: fam for fam, fs in families.items() for f in fs}
        self.ext = sorted({e for e, _, _ in routes if e not in self.form_of})
        self.free_ext = [e for e in self.ext if e not in self.clamped]
        self.cpl = [f'{e}:{s}' for e, s, _ in routes]
        check(len(set(self.cpl)) == len(self.cpl), 'one complex per route')
        forms = [f for fs in families.values() for f in fs]
        self.species = self.free_ext + forms + self.cpl
        self.N = len(self.species)
        self.idx = {s: i for i, s in enumerate(self.species)}
        self.steps = [(fam, fs[i], fs[i + 1]) for fam, fs in families.items() for i in range(len(fs) - 1)]
        self.rx = []
        for (e, s, q), c in zip(routes, self.cpl):
            self.rx.append(({e: 1, s: 1}, {c: 1}))
            self.rx.append(({c: 1}, {e: 1, q: 1}))
        S = sp.zeros(self.N, len(self.rx))
        for j, (a, b) in enumerate(self.rx):
            for s, m in a.items():
                if s in self.idx: S[self.idx[s], j] -= m
            for s, m in b.items():
                if s in self.idx: S[self.idx[s], j] += m
        self.S = S
        L = []
        for e in self.free_ext:
            row = [0] * self.N; row[self.idx[e]] = 1
            for c in self.cpl:
                if c.split(':')[0] == e: row[self.idx[c]] = 1
            L.append(row)
        for fam, fs in families.items():
            row = [0] * self.N
            for f in fs: row[self.idx[f]] = 1
            for c in self.cpl:
                e, s = c.split(':')
                row[self.idx[c]] += (s in fs) + (e in fs)
            L.append(row)
        self.L = sp.Matrix(L)
        self.k = len(L); self.r = self.N - self.k
        self.free = self.free_ext + [fs[0] for fs in families.values()]
        self.dep = [s for s in self.species if s not in self.free]
        self.al = {c: sp.Symbol(f'alpha_{c}', positive=True) for c in self.cpl}
        self.v = {c: sp.Symbol(f'v_{c}') for (e, s, q), c in zip(routes, self.cpl) if self.is_kin(s, q)}
        self.x = {s: sp.Symbol(f'x_{s}', positive=True) for s in self.species}

    def is_kin(self, s, q):
        fs = self.families[self.form_of[s]]
        return fs.index(q) == fs.index(s) + 1

    def step_routes(self, st):
        _, a, b = st
        kin = [c for (e, s, q), c in zip(self.routes, self.cpl) if (s, q) == (a, b)]
        pho = [c for (e, s, q), c in zip(self.routes, self.cpl) if (s, q) == (b, a)]
        return kin, pho

    def rates(self):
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
            b1 = f1 + b2 - f2; sig = f1 + b2
            out[c] = dict(f1=f1, b1=b1, f2=f2, b2=b2, sigma=sig, alpha=f1 / sig, phi=f1 * f2 / sig, beta=b1 * b2 / sig, J=f2 - b2)
        return out

    def Ktilde(self, fl):
        K = sp.zeros(len(self.rx), self.N)
        for i, c in enumerate(self.cpl):
            for j, (fk, bk) in ((2 * i, ('f1', 'b1')), (2 * i + 1, ('f2', 'b2'))):
                a, b = self.rx[j]
                for s, m in a.items():
                    if s in self.idx: K[j, self.idx[s]] += fl[c][fk] * m
                for s, m in b.items():
                    if s in self.idx: K[j, self.idx[s]] -= fl[c][bk] * m
        return K

    def D_of_step(self, st, fl):
        kin, pho = self.step_routes(st)
        return sum(fl[c]['beta'] for c in kin) + sum(fl[c]['phi'] for c in pho)

    def kernel(self, v=None):
        v = self.v if v is None else v
        k = self.k; rows = {}
        for i, s in enumerate(self.free):
            e = [0] * k; e[i] = 1; rows[s] = sp.Matrix([e])
        zero = sp.zeros(1, k)
        enz = lambda e: rows[e] if e in rows else zero        # clamped external enzymes: z = 0
        done = set(self.free)
        pending = list(self.steps)
        while pending:                                        # feed-forward order
            for st in pending:
                kin, pho = self.step_routes(st)
                es = [c.split(':')[0] for c in kin + pho]
                if st[1] in rows and all(e in rows or e in self.clamped for e in es):
                    P = pho[0].split(':')[0]
                    rows[st[2]] = rows[st[1]] + sum((v[c] * (enz(c.split(':')[0]) - enz(P)) for c in kin), zero)
                    pending.remove(st); break
            else:
                check(False, 'the network is not feed-forward')
        for (e, s, q), c in zip(self.routes, self.cpl):
            rows[c] = enz(e) + self.al[c] * rows[s] + (1 - self.al[c]) * rows[q]
        return sp.Matrix.vstack(*[rows[s] for s in self.species])

    def check_factorization(self):
        """S K~ R~ = 0 and kappa = det (S K~)[dep, dep] = (-1)^r prod sigma prod D (as for the modules)"""
        check((self.L * self.S).is_zero_matrix and self.L.rank() == self.k and self.S.rank() == self.r, 'laws and rank')
        fl = self.rates(); A = self.S * self.Ktilde(fl)
        sub = {self.al[c]: fl[c]['alpha'] for c in self.cpl}
        for st in self.steps:
            D = self.D_of_step(st, fl)
            for c in self.step_routes(st)[0]:
                sub[self.v[c]] = fl[c]['J'] / D
        Rk = self.kernel().subs(sub)
        fi = [self.idx[s] for s in self.free]
        check(Rk.extract(fi, list(range(self.k))) == sp.eye(self.k) and self.L.extract(list(range(self.k)), fi) == sp.eye(self.k),
              'identity blocks')
        for e in A * Rk:
            check(sp.expand(sp.numer(sp.together(e))) == 0, 'S K~ R~ = 0')
        T = [self.idx[s] for s in self.dep]
        kap = A.extract(T, T).det(method='berkowitz')
        prod = sp.Mul(*[fl[c]['sigma'] for c in self.cpl]) * sp.Mul(*[self.D_of_step(st, fl) for st in self.steps])
        check(sp.expand(sp.numer(sp.together(kap - (-1) ** self.r * prod))) == 0, 'kappa = (-1)^r prod sigma prod D')

    def F(self):
        """det(L X R~) by fraction-free elimination over Z[x, v, alpha] (python-flint), returned as a sympy polynomial"""
        X = sp.diag(*[self.x[s] for s in self.species])
        G = (self.L * X * self.kernel()).applyfunc(sp.expand)
        return det_poly(G)

    def substitute(self, F, W=1):
        """x_E = u_E + W * (complexes of E as enzyme) for every enzyme that is a species (conserved external or form)"""
        enz = sorted({c.split(':')[0] for c in self.cpl} - set(self.clamped))
        self.u = {e: sp.Symbol(f'u_{e}', positive=True) for e in enz}
        sub = {self.x[e]: self.u[e] + sp.Rational(W) * sum(self.x[c] for c in self.cpl if c.split(':')[0] == e) for e in enz}
        return sp.expand(F.subs(sub))

    def vertices(self):
        kinv = [c for c in self.cpl if c in self.v]
        per = []
        for st in self.steps:
            kin = self.step_routes(st)[0]
            per.append([(kin, vt) for vt in step_vertices(len(kin))])
        out = []
        for combo in itertools.product(*per):
            d = {}
            for kin, vt in combo:
                d.update({self.v[c]: z for c, z in zip(kin, vt)})
            out.append(d)
        return out

    def min_vertex_coefficients(self, Fs):
        """minimum over the closure vertices of every coefficient (in the concentration variables) of Fs, exactly:
        integer values evaluated as a matrix product (all values far below 2^53)"""
        import numpy as np
        pv = [self.v[c] for c in self.cpl if c in self.v] + [self.al[c] for c in self.cpl]
        cvars = sorted(Fs.free_symbols - set(pv), key=str)
        P = sp.Poly(Fs, *cvars)
        coefs = [sp.Poly(c, *pv).as_dict() for _, c in P.terms()]
        pmons = sorted({m for d in coefs for m in d})
        C = np.array([[d.get(m, 0) for m in pmons] for d in coefs], dtype=float)
        pts = []
        for vv in self.vertices():
            vt = [vv[p] for p in pv[:len(self.v)]]
            for a in itertools.product((0, 1), repeat=len(self.cpl)):
                pts.append(vt + list(a))
        Pm = np.array([[np.prod([z ** e for z, e in zip(pt, m)]) for m in pmons] for pt in pts], dtype=float).T
        check(np.abs(C).sum(axis=1).max() * 1.0 < 2 ** 50, 'exact in floating point')
        vals = C @ Pm
        return [int(round(x)) for x in vals.min(axis=1)], len(pts)

def det_poly(G):
    """exact determinant of a square matrix of polynomials with integer coefficients (Bareiss over fmpz_mpoly)"""
    import flint
    gens = sorted(set().union(*[e.free_symbols for e in G]), key=str)
    ctx = flint.fmpz_mpoly_ctx.get(tuple(str(g) for g in gens), 'lex')
    def conv(e):
        if e == 0:
            return ctx.from_dict({})
        d = sp.Poly(e, *gens).as_dict()
        check(all(c == int(c) for c in d.values()), 'integer coefficients')
        return ctx.from_dict({m: int(c) for m, c in d.items()})
    n = G.shape[0]
    M = [[conv(G[i, j]) for j in range(n)] for i in range(n)]
    sign, prev = 1, ctx.from_dict({(0,) * len(gens): 1})
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return sp.Integer(0)
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[k][k] * M[i][j] - M[i][k] * M[k][j]
                q, r = divmod(num, prev)
                check(r == 0, 'exact division in Bareiss elimination')
                M[i][j] = q
        prev = M[k][k]
    d = M[n - 1][n - 1] if sign == 1 else -M[n - 1][n - 1]
    return sp.Add(*[sp.Integer(int(c)) * sp.Mul(*[g ** e for g, e in zip(gens, m)]) for m, c in d.to_dict().items()]) if d != 0 else sp.Integer(0)


# ---------------- exact arithmetic over Z[...] with python-flint (fast path used by verify_composition.py) ----------------

def names_of(net):
    enz = sorted({c.split(':')[0] for c in net.cpl})
    return ([f'x_{s}' for s in net.species] + [f'u_{e}' for e in enz] + [str(net.v[c]) for c in net.cpl if c in net.v]
            + [str(net.al[c]) for c in net.cpl] + [f'{t}_{c}' for c in net.cpl for t in ('f1', 'b2', 'f2')])


def ring(names):
    import flint
    names = sorted(set(names))
    return flint.fmpz_mpoly_ctx.get(tuple(names), 'lex')


def to_flint(e, ctx):
    e = sp.expand(e)
    if e == 0:
        return ctx.from_dict({})
    syms = sorted(e.free_symbols, key=str)
    if not syms:
        check(e == int(e), 'integer constant')
        return ctx.from_dict({(0,) * len(ctx.names()): int(e)})
    pos = {n: i for i, n in enumerate(ctx.names())}
    n = len(pos)
    d = {}
    for m, c in sp.Poly(e, *syms).as_dict().items():
        check(c == int(c), 'integer coefficients')
        ex = [0] * n
        for s, k in zip(syms, m):
            ex[pos[str(s)]] = k
        d[tuple(ex)] = int(c)
    return ctx.from_dict(d)


def gen(ctx, name):
    return ctx.gens()[list(ctx.names()).index(name)]


def det_flint(M, ctx):
    n = len(M)
    M = [row[:] for row in M]
    one = ctx.from_dict({(0,) * len(ctx.names()): 1})
    sign, prev = 1, one
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return ctx.from_dict({})
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, r = divmod(M[k][k] * M[i][j] - M[i][k] * M[k][j], prev)
                check(r == 0, 'exact division in Bareiss elimination')
                M[i][j] = q
        prev = M[k][k]
    return M[n - 1][n - 1] if sign == 1 else -M[n - 1][n - 1]


def F_flint(net, ctx, subst=False, W=1):
    """det(L X R~) over Z[x, v, alpha], with x_E = u_E + W * (complexes of E) for every enzyme species if subst"""
    Rk = net.kernel()
    R = [[to_flint(Rk[i, j], ctx) for j in range(net.k)] for i in range(net.N)]
    enz = {c.split(':')[0] for c in net.cpl} - set(net.clamped)
    xs = []
    for s in net.species:
        if subst and s in enz:
            xs.append(gen(ctx, f'u_{s}') + W * sum((gen(ctx, f'x_{c}') for c in net.cpl if c.split(':')[0] == s), ctx.from_dict({})))
        else:
            xs.append(gen(ctx, f'x_{s}'))
    G = [[sum((int(net.L[i, s]) * xs[s] * R[s][j] for s in range(net.N) if net.L[i, s] != 0), ctx.from_dict({}))
          for j in range(net.k)] for i in range(net.k)]
    return det_flint(G, ctx)


def check_factorization_flint(net, ctx):
    """S K~ R~ = 0 at every steady state and kappa = det (S K~)[dep, dep] = (-1)^r prod_steps N_step, where
    N_step = D * prod_{routes of the step} sigma, so that prod sigma prod D = prod N_step. Exact over Z[f1, b2, f2]."""
    check((net.L * net.S).is_zero_matrix and net.L.rank() == net.k and net.S.rank() == net.r, 'laws and rank')
    zero = ctx.from_dict({})
    F1 = {c: gen(ctx, f'f1_{c}') for c in net.cpl}
    B2 = {c: gen(ctx, f'b2_{c}') for c in net.cpl}
    F2 = {c: gen(ctx, f'f2_{c}') for c in net.cpl}
    for st in net.steps:
        kin, pho = net.step_routes(st)
        F2[pho[0]] = B2[pho[0]] + sum((F2[c] - B2[c] for c in kin), zero)
    B1 = {c: F1[c] + B2[c] - F2[c] for c in net.cpl}
    sig = {c: F1[c] + B2[c] for c in net.cpl}
    J = {c: F2[c] - B2[c] for c in net.cpl}
    Nst, step_of = {}, {}
    for st in net.steps:
        kin, pho = net.step_routes(st)
        rs = kin + pho
        tot = zero
        for c in kin:
            t = B1[c] * B2[c]
            for o in rs:
                if o != c: t = t * sig[o]
            tot += t
        t = F1[pho[0]] * F2[pho[0]]
        for o in rs:
            if o != pho[0]: t = t * sig[o]
        Nst[st] = tot + t
        for c in rs: step_of[c] = st
    Den = ctx.from_dict({(0,) * len(ctx.names()): 1})
    for c in net.cpl: Den = Den * sig[c]
    for st in net.steps: Den = Den * Nst[st]
    # atoms: alpha_c = F1/sigma_c, v_c = J_c prod_{step} sigma / N_step
    atom = {}
    for c in net.cpl:
        atom[str(net.al[c])] = (F1[c], sig[c])
    for c in net.v:
        st = step_of[c]; kin, pho = net.step_routes(st)
        num = J[c]
        for o in kin + pho: num = num * sig[o]
        atom[str(net.v[c])] = (num, Nst[st])
    Rk = net.kernel()
    syms = sorted(set(net.al.values()) | set(net.v.values()), key=str)
    R = []
    for i in range(net.N):
        row = []
        for j in range(net.k):
            e = sp.expand(Rk[i, j]); acc = zero
            if e != 0:
                for m, c in sp.Poly(e, *syms).as_dict().items():
                    num, den = ctx.from_dict({(0,) * len(ctx.names()): int(c)}), ctx.from_dict({(0,) * len(ctx.names()): 1})
                    for s_, k_ in zip(syms, m):
                        check(k_ <= 1, 'kernel entries of degree <= 1 in each parameter')
                        if k_:
                            a, b = atom[str(s_)]; num = num * a; den = den * b
                    q, r = divmod(Den * num, den)
                    check(r == 0, 'common denominator')
                    acc += q
            row.append(acc)
        R.append(row)
    # K~ rows: reaction 2i: E + S -> E:S (f1, b1); 2i+1: E:S -> E + Q (f2, b2)
    fl = {c: dict(f1=F1[c], b1=B1[c], f2=F2[c], b2=B2[c]) for c in net.cpl}
    K = [[zero] * net.N for _ in net.rx]
    for i, c in enumerate(net.cpl):
        for j, (fk, bk) in ((2 * i, ('f1', 'b1')), (2 * i + 1, ('f2', 'b2'))):
            a, b = net.rx[j]
            for s, m in a.items():
                if s in net.idx: K[j][net.idx[s]] = K[j][net.idx[s]] + m * fl[c][fk]
            for s, m in b.items():
                if s in net.idx: K[j][net.idx[s]] = K[j][net.idx[s]] - m * fl[c][bk]
    A = [[sum((int(net.S[s, q]) * K[q][t] for q in range(len(net.rx)) if net.S[s, q] != 0), zero) for t in range(net.N)]
         for s in range(net.N)]
    for s in range(net.N):
        for j in range(net.k):
            check(sum((A[s][t] * R[t][j] for t in range(net.N)), zero) == 0, 'S K~ R~ = 0')
    T = [net.idx[s] for s in net.dep]
    kap = det_flint([[A[a][b] for b in T] for a in T], ctx)
    target = ctx.from_dict({(0,) * len(ctx.names()): (-1) ** net.r})
    for st in net.steps: target = target * Nst[st]
    check(kap == target, 'kappa = (-1)^r prod sigma prod D')


def min_vertex_flint(net, F, ctx):
    """minimum over the closure vertices of every coefficient of F (flint, substituted) in the concentration variables"""
    import numpy as np
    names = list(ctx.names())
    pnames = [str(net.v[c]) for c in net.cpl if c in net.v] + [str(net.al[c]) for c in net.cpl]
    ppos = [names.index(p) for p in pnames]
    cpos = [i for i in range(len(names)) if i not in ppos]
    groups = {}
    for m, c in F.terms():
        cm = tuple(m[i] for i in cpos); pm = tuple(m[i] for i in ppos)
        groups.setdefault(cm, {})[pm] = int(c)
    pmons = sorted({pm for d in groups.values() for pm in d})
    C = np.array([[d.get(m, 0) for m in pmons] for d in groups.values()], dtype=float)
    check(np.abs(C).sum(axis=1).max() < 2 ** 50, 'exact in floating point')
    pts = []
    for vv in net.vertices():
        vt = [vv[net.v[c]] for c in net.cpl if c in net.v]
        for a in itertools.product((0, 1), repeat=len(net.cpl)):
            pts.append(vt + list(a))
    E = np.array(pmons, dtype=float)                      # monomials x parameters
    P = np.array(pts, dtype=float)                        # points x parameters
    vals = np.ones((len(pmons), len(pts)))
    for j in range(E.shape[1]):
        vals *= np.power(P[:, j][None, :], E[:, j][:, None])
    out = C @ vals
    return [int(round(z)) for z in out.min(axis=1)], len(pts)
