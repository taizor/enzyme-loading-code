"""Fast universal formulas via Cauchy-Binet: coef(m) = sum over injective assignments of the monomial's factors to
DISTINCT columns (own column, or the enzyme column with weight W; u_E -> enzyme column) of det L[:,S] * det R[S,:] * W^k.
Same conventions/output as casc_univ.py (sign: det, not normalised)."""
import sys, pickle, itertools, time, sympy as sp
from multiprocessing import Pool
from casc_univ import setup, lawvec, rowvec, enzyme_of, patterns, law_feasible, W
def coefficient_fast(S, mono):
    occ = list(mono)  # occurrences
    def cols(v):
        if v[0] == "u": return [(("E", v[1]), 0)]
        out = [(v, 0)]; E = enzyme_of(S, v[0], v[1])
        if E: out.append((("E", E), 1))
        return out
    seen = set(); total = sp.Integer(0)
    for ch in itertools.product(*[cols(v) for v in occ]):
        cs = [c for c, _ in ch]
        if len(set(cs)) < len(cs): continue
        key = tuple(sorted(zip(map(str, cs), map(str, occ))))
        if key in seen: continue
        seen.add(key)
        Lm = sp.Matrix.hstack(*[lawvec(S, "enz", name=c[1]) if c[0] == "E" else lawvec(S, c[0], c[1]) for c in cs])
        dl = Lm.det()
        if dl == 0: continue
        rows = []
        for c in cs:
            if c[0] == "E": rows.append(rowvec(S, "enz", None, name=c[1]))
            else:
                kind, t, lab = c; x = sp.Symbol(f"{ {'X': 'x', 'KX': 'p', 'PX': 'q'}[kind] }{t}_{lab}")
                rows.append(rowvec(S, kind, t, x))
        dr = sp.Matrix.vstack(*rows).det(method="berkowitz")
        total += dl * dr * W ** sum(k for _, k in ch)
    return sp.factor(sp.expand(total))
_S = None
def _init(T, phos):
    global _S; _S = setup(T, phos)
def _work(mono): return mono, str(coefficient_fast(_S, mono))
if __name__ == "__main__":
    T = int(sys.argv[1]); phos = sys.argv[2].split(","); out = sys.argv[3]
    S = setup(T, phos); t0 = time.time()
    pats = [p for p in patterns(S) if len(p) == S["D"] and law_feasible(S, p)]
    print(f"T = {T}, phos = {phos}: {len(pats)} law-feasible patterns ({time.time()-t0:.0f}s)", flush=True)
    res = []
    with Pool(2, initializer=_init, initargs=(T, phos)) as pool:
        for i, (mono, c) in enumerate(pool.imap_unordered(_work, pats, chunksize=10)):
            if c != "0": res.append((mono, c))
            if i % 200 == 0: print(i, len(res), f"{time.time()-t0:.0f}s", flush=True)
    print(f"nonzero universal formulas: {len(res)} ({time.time()-t0:.0f}s)")
    pickle.dump(dict(T=T, phos=phos, formulas=res), open(out, "wb"))
