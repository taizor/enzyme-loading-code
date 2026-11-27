"""Size-free unsafe side for kinase sharing (formulas from kshare_univ.py).
For a critical form K: search monomials with distinct variables and REALIZABLE hull vertices whose coefficient is
q(W) (W - K) with q a nonzero polynomial in W alone with nonnegative coefficients.
Realizable vertex: in every tier the path runs straight from a start corner to an end corner (1D: 0 -> n or n -> 0;
2D: any ordered pair of distinct triangle corners).  Free forms of tier t sit at the start (form 0) or, for the last tier,
also at the end (form n); kappa_t (the top form) at the end; a complex at the start (its rung 0) or at the end (last rung);
at most one variable of each type per corner (distinct species).
Weights: target species free, every other species -1 (LP over every pattern and every identification), integer recheck.
Usage: kshare_unsafe.py formulas.pkl "K1;K2;..." """
import sys, itertools, pickle, numpy as np, sympy as sp, symengine as se
from scipy.optimize import linprog
path = sys.argv[1]; d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]; F = d["formulas"]
ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{t}": ns[t] for t in range(T)}; loc["W"] = W
Ks = [sp.sympify(k, locals=loc) for k in sys.argv[2].split(";")]
def corners(t):
    n = ns[t]; return [(0,), (n,)] if m[t] == 1 else [(0, 0), (n, 0), (0, n)]
def groups(e):
    g = {}
    for s in e.free_symbols:
        st = str(s)
        if st == "W": continue
        head, j = st.rsplit("_", 1)
        t = int(head[1:].split("_")[0]) if st[0] == "k" else int(head.split("_")[0][-1])
        g.setdefault((head, t), {})[int(j)] = s
    return g
def kind_of(head): return "k" if head[0] == "k" else head.split("_")[0][:-1]   # 'x', 'f', 'c0', 'c1', 'k'
def realizable(assign):
    """assign: list of ((head, t), corner) ; checks some start/end per tier works."""
    by_t = {}
    for (h, t), c in assign: by_t.setdefault(t, []).append((kind_of(h), c))
    for t, lst in by_t.items():
        cs = corners(t); ok_t = False
        for st, en in itertools.permutations(range(len(cs)), 2):
            S, E = cs[st], cs[en]; used = set(); ok = True
            for k, c in lst:
                if c == S: slot = (k, "start")
                elif c == E: slot = (k, "end")
                else: ok = False; break
                if k == "x" and slot[1] == "end" and t != T - 1: ok = False; break
                if k == "k" and slot[1] != "end": ok = False; break
                if slot in used: ok = False; break
                used.add(slot)
            if ok: ok_t = True; break
        if not ok_t: return False
    return True
VV = pickle.load(open(path.replace(".pkl", "_V.pkl"), "rb"))
import flint
_ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); _G = _ctx.gens()
_env = {f"n{t}": _G[t] for t in range(T)}; _env["W"] = _G[T]
_VP = [(eval(v.replace("^", "**"), {}, dict(_env)), ids) for v, ids in VV.items()]
def candidates(K):
    """exact: g = (W - K) q with q a polynomial in W alone with nonnegative coefficients (flint division)."""
    idx = set(); DV = sp.expand(K) if K.has(W) else sp.expand(W - K)   # a form K (n only) means W - K; an expression in W is the divisor itself
    lin = eval(str(DV).replace("^", "**"), {}, dict(_env))
    for g, ids in _VP:
        if not isinstance(g, flint.fmpz_mpoly) or g.degrees()[T] == 0: continue
        q, r = divmod(g, lin)
        if r == 0 and all(all(x == 0 for x in e[:T]) and c >= 0 for e, c in q.to_dict().items()): idx.update(ids)
    return sorted(idx)
def search(K):
    hits = []
    cand = sorted(candidates(K), key=lambda i: (F[i][1].count('_'), i))   # fewest position symbols first
    for i in cand:
        mono, c = F[i]
        if any(mono.count(v) > 1 for v in mono): continue
        e = sp.sympify(c, locals=loc)
        if not e.has(W): continue
        g = sorted(groups(e).items(), key=lambda kv: str(kv[0]))
        for ch in itertools.product(*[corners(t) for (h, t), _ in g]):
            assign = [(key, c_) for (key, _), c_ in zip(g, ch)]
            if not realizable(assign): continue
            sub = {}
            for ((h, t), syms), pt in zip(g, ch):
                for j, s in syms.items(): sub[s] = pt[j]
            val = sp.expand(e.subs(sub))
            q = sp.cancel(val / (K if K.has(W) else (W - K)))
            if q.free_symbols <= {W} and q != 0 and sp.Poly(q, W).degree() >= 0 and all(cc >= 0 for cc in sp.Poly(q, W).coeffs()):
                hits.append((mono, dict(assign), sp.factor(q))); break
        if len(hits) >= 6: break
    return hits
def weights(target):
    slots = sorted(set(target), key=str); tvec = np.r_[np.ones(len(slots)), 0]; rows = []
    for mono, _ in F:
        labs = sorted(set(mono), key=str); mult = {v: mono.count(v) for v in labs}
        opts = [[None] + [s for s in slots if (s[0] == "u" and v == s) or (s[0] != "u" and v[:-1] == s[:-1])] for v in labs]
        for ch in itertools.product(*opts):
            used = [s for s in ch if s is not None]
            if len(used) != len(set(used)): continue
            vec = np.zeros(len(slots) + 1)
            for v, s in zip(labs, ch):
                if s is None: vec[-1] += mult[v]
                else: vec[slots.index(s)] += mult[v]
            if not (None not in ch and sorted(used, key=str) == slots and all(mult[v] == 1 for v in labs)): rows.append(vec)
    R = np.unique(np.array(rows), axis=0)
    res = linprog(np.r_[np.zeros(len(slots)), -1.0], A_ub=-(tvec[None, :] - R), b_ub=-np.ones(len(R)),
                  bounds=[(-100, 100)] * len(slots) + [(-100, -1)], method="highs")
    if res.status != 0: return None, len(R)
    for sc in (1, 2, 4, 8):
        w = np.round(res.x * sc)
        if np.all((tvec - R) @ w >= 1): return dict(zip(slots, w[:-1])), w[-1], len(R)
    return None, len(R)
if __name__ == "__main__":
    import os; ONLY = os.environ.get('ONLY')
    for jK, K in enumerate(Ks):
        if ONLY is not None and str(jK) not in ONLY.split(','): continue
        hits = search(K); print(f"form {K}: {len(hits)} candidate targets", flush=True)
        for mono, assign, q in hits:
            wres = weights(mono)
            print(f"   target {mono}\n      vertex {assign}\n      coefficient = ({q}) * (W - K); weights {wres}", flush=True)
            if wres[0] is not None: break
