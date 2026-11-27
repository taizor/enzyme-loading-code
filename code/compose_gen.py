"""Generic module-wise Phi-Jacobian determinants for enzymatic networks built by build_ext, and the convergence
composition identity
   det G = sum_{a,b in {0,1}} D_C(a, b) * A[a] * B[b]
for a module C driven by two enzymes ya (output of module A) and yb (output of module B):
   D_C(a, b): C's determinant with ya clamped (0) / standalone (1), likewise yb;
   A[0], A[1]: coefficients of t^0, t^1 when ya's entry in its own conservation law is t (same for B)."""
import sys, numpy as np
from famlaws import build_ext, family_laws


class Net:
    def __init__(self, conv, modules, pivots):
        """modules: {name: [species]} partition; pivots: {law-defining species: pivot species}"""
        self.crn, self.sp = build_ext(conv); self.ix = {s: i for i, s in enumerate(self.sp)}
        L, _, _ = family_laws(self.crn); self.L = L
        self.mod_of = {s: m for m, ss in modules.items() for s in ss}
        assert sorted(self.mod_of) == sorted(self.sp), set(self.sp) ^ set(self.mod_of)
        self.modules = modules
        self.laws = {}
        for key, piv in pivots.items():
            rows = [i for i in range(L.shape[0]) if L[i, self.ix[key]] > .5]; assert len(rows) == 1
            self.laws[key] = (L[rows[0]], piv, self.mod_of[piv])
        self.enz_forms = [E for E in {c[0] for c in conv} if any(E in (c[1], c[2]) for c in conv)]

    def jac(self, f, b, x):
        N = self.crn.S @ (f[:, None] * self.crn.nu_p.T - b[:, None] * self.crn.nu_m.T); M = N / x[None, :]
        for y in self.enz_forms:
            for c in [s for s in self.sp if s.startswith(y + ":")]: M[self.ix[y]] += M[self.ix[c]]
        return M

    def G(self, M, mods, standalone=(), weights=None):
        weights = weights or {}
        cols = [s for m in mods for s in self.modules[m]] + list(standalone)
        lawk = [k for k, (_, piv, m) in self.laws.items() if m in mods]
        rows = [s for s in cols if s not in [self.laws[k][1] for k in lawk] and s not in standalone]
        ci = [self.ix[c] for c in cols]
        Gm = [M[self.ix[s], ci] for s in rows]
        for k in lawk:
            v = self.laws[k][0][ci].copy()
            if k in weights: v[cols.index(weights[k][0])] = weights[k][1]
            Gm.append(v)
        for y in standalone:
            Gm.append(np.array([1.0 if (c == y or c.startswith(y + ":")) else 0.0 for c in cols]))
        return np.linalg.det(np.array(Gm))


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "conv1"
    up = [("E1", "A", "Ap"), ("E2", "Ap", "A"), ("E3", "B", "Bp"), ("E4", "Bp", "B")]
    downs = {"conv1": [("Ap", "C", "Cp"), ("Bp", "C", "Cp"), ("P", "Cp", "C")],
             "prime": [("Ap", "C", "Cp"), ("Bp", "Cp", "Cpp"), ("P", "Cpp", "Cp"), ("P", "Cp", "C")],
             "convdual": [("Ap", "C", "Cp"), ("Ap", "Cp", "Cpp"), ("Bp", "C", "Cp"), ("Bp", "Cp", "Cpp"), ("P", "Cpp", "Cp"), ("P", "Cp", "C")]}
    conv = up + downs[which]
    crn0, sp0 = build_ext(conv)
    modA = ["A", "Ap", "E1", "E2", "E1:A", "E2:Ap"]; modB = ["B", "Bp", "E3", "E4", "E3:B", "E4:Bp"]
    modC = [s for s in sp0 if s not in modA + modB]
    net = Net(conv, {"A": modA, "B": modB, "C": modC}, {"E1": "E1", "E2": "E2", "A": "A", "E3": "E3", "E4": "E4", "B": "B", "P": "P", "C": "C"})
    rng = np.random.default_rng(0); crn = net.crn; k = crn.ker.shape[1]; n = crn.Sp
    werr = 0; signs = set()
    for trial in range(2000):
        J = crn.ker @ (rng.normal(0, 1, k) * np.exp(rng.normal(0, 1, k)))
        a = np.abs(J) * (1 + np.exp(rng.normal(0, 1.5, crn.R))); f, b = (a + J) / 2, (a - J) / 2
        x = np.exp(rng.normal(0, 1.5, n))
        for E in ["E1", "E2", "E3", "E4", "Ap", "Bp", "P"]:     # all loadings <= 1
            x[net.ix[E]] = sum(x[net.ix[c]] for c in net.sp if c.startswith(E + ":")) * (1 + np.exp(rng.normal(-1, 2)))
        M = net.jac(f, b, x)
        full = net.G(M, ["A", "B", "C"])
        lin = lambda F: (F(0.0), F(1.0) - F(0.0))
        A = lin(lambda t: net.G(M, ["A"], weights={"A": ("Ap", t)}))
        B = lin(lambda t: net.G(M, ["B"], weights={"B": ("Bp", t)}))
        D = {(a_, b_): net.G(M, ["C"], standalone=[y for y, m in (("Ap", a_), ("Bp", b_)) if m]) for a_ in (0, 1) for b_ in (0, 1)}
        terms = [D[(a_, b_)] * A[a_] * B[b_] for a_ in (0, 1) for b_ in (0, 1)]
        werr = max(werr, abs(abs(full) - abs(sum(terms))) / sum(abs(t) for t in terms))
        signs.add(tuple(int(np.sign(t)) for t in terms) + (int(np.sign(full)),))
    print(f"{which}: identity det G = sum_ab D_C(a,b) A[a] B[b]: max relative error of |det G| vs |sum| {werr:.1e} (global sign = ordering constant)")
    print(f"   sign tuples (4 terms, det G) at loading<=1 states: {signs}")
