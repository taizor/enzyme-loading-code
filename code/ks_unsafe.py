"""Size-free unsafe side of kinase sharing KS(nA, nB).
For a target monomial (variables of ks_univ types) and a hull vertex (tier A corners of the 1D box, tier B corners of the
triangle nB*T), check that the target's coefficient is c * (W - K) (or c (W+1)(W - K)) with c > 0 constant, that the B corners
used lie on ONE straight path (all B steps along d_K: corners (k, 0); or all along d_A: corners (0, k)), so the vertex is a
limit of real rates, and find integer weights on the target species (others -1) such that no other monomial of the generic
support (every nonzero universal pattern, every identification of its variables with target species of the same type)
reaches the target's weight (LP, then exact integer recheck).  Usage: ks_unsafe.py"""
import itertools, pickle, numpy as np, sympy as sp
from scipy.optimize import linprog
F = pickle.load(open("ks_univ.pkl", "rb")); FD = {m: sp.sympify(c) for m, c in F}
W = sp.Symbol("W"); nA, nB = sp.symbols("nA nB", positive=True)
aP = nB * (nA + 2) - 1; aK = nA * (nB + 2) - 1
def isA(s): return str(s)[0] in "apqk"
def vertex_search(mono, K):
    e = FD[mono]; ss = sorted([s for s in e.free_symbols if s != W], key=str)
    As = [s for s in ss if isA(s)]; Bn = sorted({str(s).split("_")[0].rstrip("p") + "_" + str(s).split("_")[1] for s in ss if not isA(s)})
    hits = []
    for ca in itertools.product(*[((-1, nA - 1) if str(s)[0] == "q" else (0, nA)) for s in As]):
        for path in ("dK", "dA"):
            corners = [(0, 0), (nB, 0)] if path == "dK" else [(0, 0), (0, nB)]
            for cb in itertools.product(corners, repeat=len(Bn)):
                sub = dict(zip(As, ca))
                for nm, (u, v) in zip(Bn, cb):
                    base, lab = nm.split("_"); sub[sp.Symbol(f"{base}_{lab}")] = u; sub[sp.Symbol(f"{base}p_{lab}")] = v
                g = sp.expand(e.subs(sub))
                for form, base_ in (("W - K", W - K), ("(W+1)(W - K)", (W + 1) * (W - K))):
                    r = sp.cancel(g / base_)
                    if r.is_number and r > 0: hits.append((dict(zip([str(s) for s in As], ca)), path, dict(zip(Bn, cb)), form, r))
    return hits
def support_rows(target, spec, other):
    """all competitor weight rows: for every pattern and every injective identification of its variables with target slots
    of the same type (or 'other'), the vector of target-slot multiplicities and the count of 'other' variables."""
    slots = list(spec); rows = []
    for m, _ in F:
        labs = sorted(set(m), key=str); mult = {v: m.count(v) for v in labs}
        opts = [[None] + [s for s in slots if (s[0] == "u" and v == s) or (s[0] != "u" and v[0] == s[0])] for v in labs]
        for ch in itertools.product(*opts):
            used = [s for s in ch if s is not None]
            if len(used) != len(set(used)): continue
            vec = np.zeros(len(slots) + 1)
            for v, s in zip(labs, ch):
                if s is None: vec[-1] += mult[v]
                else: vec[slots.index(s)] += mult[v]
            is_t = sorted(used, key=str) == sorted(slots, key=str) and all(mult[v] == 1 for v in labs) and None not in ch
            if not is_t: rows.append(vec)
    return np.unique(np.array(rows), axis=0)
def weights(target):
    slots = sorted(set(target), key=str); tvec = np.r_[np.ones(len(slots)), 0]
    R = support_rows(target, {s: 0 for s in slots}, 0)
    # variables: weight per slot (free), other weight o <= -1; constraints: (tvec - row) . (w, o) >= 1
    A = -(tvec[None, :] - R); b = -np.ones(len(R))
    res = linprog(np.r_[np.zeros(len(slots)), -1.0], A_ub=A, b_ub=b, bounds=[(-50, 50)] * len(slots) + [(-50, -1)], method="highs")
    if res.status != 0: return None, len(R)
    w = np.round(res.x * 4); ok = np.all((tvec - R) @ w >= 1)
    return (dict(zip(slots, w[:-1])), w[-1], ok), len(R)
if __name__ == "__main__":
    for K, name in ((aP, "aP"), (aK, "aK")):
        print(f"form {name} = {K}")
        for m, _ in F:
            if any(m.count(v) > 1 for v in m): continue
            e = FD[m]
            if not e.has(W): continue
            hits = vertex_search(m, K)
            if not hits: continue
            res, nrows = weights(m)
            print(f"  target {m}: {len(hits)} straight-path vertices, e.g. A {hits[0][0]}, path {hits[0][1]}, B {hits[0][2]}, coefficient {hits[0][4]} * {hits[0][3]}")
            print(f"    weights: {res}; competitor rows {nrows}", flush=True)
            if res and res[2]: break
