"""Universal coefficient formulas for the shared-phosphatase motif (Conjecture 8' programme).

-det(L X R~) expanded in concentrations, with x_E1 = u1 + W X_E1, x_P = uP + W X_P, x_K = uK + W X_KB.
The coefficient of a concentration monomial m only involves the species of supp(m) and the enzymes, so it is a
UNIVERSAL polynomial in W, the positions of those species and kappa = a_n (position of K = A_top):
   type   law row           T (kernel coords theta, delta, uA, uB)
   A(a)   e2                (-1, a, 1, 0)
   EA(p)  e0 + e2           (0, p, 1, 0)
   PA(q)  e1 + e2           (0, q, 1, 0)
   B(b)   e3                -zK + b D2 + uB,  zK = (-1, kappa, 1, 0), D2 = (-2, kappa + 1, 1, 0)
   KB(g)  e2 + e3           g D2 + uB
   PB(h)  e1 + e3           h D2 + uB
   E1 e0 (1,0,0,0); P e1 (1,-1,0,0); K e2 zK.
Enumerates all type patterns (multisets of 4 variables up to relabelling) and stores their formulas."""
import sys, pickle, itertools, sympy as sp
W, kap = sp.symbols("W kappa")
TYPES = ["A", "EA", "PA", "B", "KB", "PB"]
POSNAME = {"A": "a", "EA": "p", "PA": "q", "B": "b", "KB": "g", "PB": "h"}
LAW = {"A": (0, 0, 1, 0), "EA": (1, 0, 1, 0), "PA": (0, 1, 1, 0), "B": (0, 0, 0, 1), "KB": (0, 0, 1, 1), "PB": (0, 1, 0, 1),
       "E1": (1, 0, 0, 0), "P": (0, 1, 0, 0), "K": (0, 0, 1, 0)}
ENZ = {"EA": "E1", "PA": "P", "PB": "P", "KB": "K"}
zK = sp.Matrix([[-1, kap, 1, 0]]); D2 = sp.Matrix([[-2, kap + 1, 1, 0]]); uB = sp.Matrix([[0, 0, 0, 1]])

def Tvec(t, x):
    if t == "A": return sp.Matrix([[-1, x, 1, 0]])
    if t == "EA": return sp.Matrix([[0, x, 1, 0]])
    if t == "PA": return sp.Matrix([[0, x, 1, 0]])
    if t == "B": return -zK + x * D2 + uB
    if t in ("KB", "PB"): return x * D2 + uB
    if t == "E1": return sp.Matrix([[1, 0, 0, 0]])
    if t == "P": return sp.Matrix([[1, -1, 0, 0]])
    if t == "K": return zK

def pos(v):
    t, l = v; return sp.Symbol(f"{POSNAME[t]}{l}")

def conc(v):
    if isinstance(v, str): return sp.Symbol(v)
    t, l = v; return sp.Symbol(f"x_{t}{l}")

def coefficient(mono):
    """mono: tuple of variables ('u1' | 'uP' | 'uK' | (type, label)); returns the universal coefficient."""
    vs = sorted(set(mono), key=str)
    val = {}; Tm = {}
    for v in vs:
        if isinstance(v, tuple): val[v] = conc(v); Tm[v] = Tvec(v[0], pos(v))
    u = {"E1": sp.Symbol("u1"), "P": sp.Symbol("uP"), "K": sp.Symbol("uK")}
    for e in ("E1", "P", "K"):
        val[e] = u[e] + W * sum((conc(v) for v in vs if isinstance(v, tuple) and ENZ.get(v[0]) == e), sp.Integer(0))
        Tm[e] = Tvec(e, None)
    M = sp.zeros(4, 4)
    for s in val:
        lw = sp.Matrix([LAW[s[0] if isinstance(s, tuple) else s]]).T
        M += val[s] * lw * Tm[s]
    P = sp.expand(-M.det(method="berkowitz"))
    target = 1
    for v in mono: target *= conc(v)
    gens = sorted(P.free_symbols & ({conc(v) for v in vs if isinstance(v, tuple)} | set(u.values())), key=str)
    if not gens: return sp.Integer(0)
    poly = sp.Poly(P, *gens)
    mon = sp.Poly(target, *gens).monoms()[0]
    return sp.factor(poly.coeff_monomial(mon))

def canon(mono):
    """canonical form under per-type relabelling (labels renumbered 1.. by sorted order of first appearance)."""
    best = None
    labels = {t: sorted({v[1] for v in mono if isinstance(v, tuple) and v[0] == t}) for t in TYPES}
    perms = [list(itertools.permutations(labels[t])) for t in TYPES]
    for choice in itertools.product(*perms):
        mp_ = {}
        for t, ls, pr in zip(TYPES, [labels[t] for t in TYPES], choice):
            for old, new in zip(ls, range(1, len(ls) + 1)): mp_[(t, pr[ls.index(old)] if False else old)] = None
        # relabel: the k-th element of the permutation gets label k
        rel = {}
        for t, pr in zip(TYPES, choice):
            for k, old in enumerate(pr): rel[(t, old)] = (t, k + 1)
        key = tuple(sorted((rel[v] if isinstance(v, tuple) else v for v in mono), key=str))
        if best is None or str(key) < str(best): best = key
    return best

def all_patterns(maxlab=4):
    V = ["u1", "uP", "uK"] + [(t, l) for t in TYPES for l in range(1, maxlab + 1)]
    seen = set()
    for m in itertools.combinations_with_replacement(range(len(V)), 4):
        mono = tuple(V[i] for i in m)
        # labels must be contiguous from 1 per type (otherwise not canonical)
        ok = True
        for t in TYPES:
            ls = sorted({v[1] for v in mono if isinstance(v, tuple) and v[0] == t})
            if ls != list(range(1, len(ls) + 1)): ok = False; break
        if not ok: continue
        c = canon(mono)
        if c in seen: continue
        seen.add(c); yield c

if __name__ == "__main__":
    import time
    t0 = time.time(); out = []
    pats = list(all_patterns()); print("patterns:", len(pats), flush=True)
    for i, m in enumerate(pats):
        c = coefficient(m)
        if c != 0: out.append((m, c))
        if i % 500 == 0: print(i, len(out), f"{time.time()-t0:.0f}s", flush=True)
    print("nonzero universal formulas:", len(out), f"({time.time()-t0:.0f}s)")
    pickle.dump([(m, str(c)) for m, c in out], open("univ_formulas.pkl", "wb"))
