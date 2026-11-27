"""Universal formulas via Cauchy-Binet with symengine (fast) — same conventions as casc_univ_fast.py.
Usage: python3 casc_univ_se.py T phos out.pkl [nproc]"""
import sys, pickle, itertools, time
import symengine as se
import numpy as np
from multiprocessing import Pool
from casc_univ import setup, patterns, law_feasible, enzyme_of, lawvec
W = se.Symbol("W")

def se_rows(S):
    """symengine versions of z, zK (with kappa symbols), delta."""
    D = S["D"]; e = lambda k: [1 if j == k else 0 for j in range(D)]
    z = {"E1": e(0)}
    for p in S["P"]: z[p] = [a - b for a, b in zip(e(0), e(S["lawP"][p]))]
    kap = [se.Symbol(f"k{t}") for t in range(S["T"] - 1)]
    zK = [z["E1"]]; dl = []
    for t in range(S["T"]):
        dl.append([a - b for a, b in zip(zK[t], z[S["phos"][t]])])
        if t < S["T"] - 1:
            zK.append([-a + kap[t] * b + c for a, b, c in zip(zK[t], dl[t], e(S["lawF"][t]))])
    return z, zK, dl, e

def det_df(Mrows):
    """division-free determinant: Laplace expansion along rows, memoised on the set of remaining columns."""
    n = len(Mrows); memo = {}
    def rec(r, mask):
        if r == n: return se.Integer(1)
        key = (r, mask)
        if key in memo: return memo[key]
        tot = se.Integer(0); sgn = 1
        for c in range(n):
            if mask >> c & 1:
                # sign = (-1)^(number of remaining columns before c)
                k = bin(mask & ((1 << c) - 1)).count("1")
                a = Mrows[r][c]
                if a != 0: tot += (-1) ** k * a * rec(r + 1, mask & ~(1 << c))
        memo[key] = se.expand(tot)
        return memo[key]
    return rec(0, (1 << n) - 1)

def coefficient_se(S, R, mono):
    z, zK, dl, e = R
    RC = S.setdefault("_rowcache", {})
    def row(c):
        if c not in RC: RC[c] = _row(c)
        return RC[c]
    def _row(c):
        if c[0] == "E":
            name = c[1]
            if name == "E1" or name in S["lawP"]: return z[name]
            return zK[int(name[1:])]
        kind, t, lab = c; x = se.Symbol(f"{ {'X': 'x', 'KX': 'p', 'PX': 'q'}[kind] }{t}_{lab}")
        u = e(S["lawF"][t])
        if kind == "X": return [-a + x * b + cc for a, b, cc in zip(zK[t], dl[t], u)]
        return [x * b + cc for b, cc in zip(dl[t], u)]
    LC = S.setdefault("_lawcache", {})
    def law(c):
        k = c if c[0] == "E" else (c[0], c[1])
        if k not in LC:
            LC[k] = (np.array(lawvec(S, "enz", name=c[1]), dtype=np.int64).ravel() if c[0] == "E"
                     else np.array(lawvec(S, c[0], c[1]), dtype=np.int64).ravel())
        return LC[k]
    def cols(v):
        if v[0] == "u": return [(("E", v[1]), 0)]
        out = [(v, 0)]; E = enzyme_of(S, v[0], v[1])
        if E: out.append((("E", E), 1))
        return out
    seen = set(); total = se.Integer(0)
    for ch in itertools.product(*[cols(v) for v in mono]):
        cs = [c for c, _ in ch]
        if len(set(cs)) < len(cs): continue
        key = tuple(sorted(zip(map(str, cs), map(str, mono))))
        if key in seen: continue
        seen.add(key)
        dl_ = int(round(np.linalg.det(np.array([law(c) for c in cs], dtype=float))))
        if dl_ == 0: continue
        dr = det_df([row(c) for c in cs])
        total += dl_ * dr * W ** sum(k for _, k in ch)
    return se.expand(total)

_S = None; _R = None
def _init(T, phos):
    global _S, _R; _S = setup(T, phos); _R = se_rows(_S)
def _work(mono): return mono, str(coefficient_se(_S, _R, mono))
def _filt(mono): return mono if (len(mono) == _S["D"] and law_feasible(_S, mono)) else None

if __name__ == "__main__":
    T = int(sys.argv[1]); phos = sys.argv[2].split(","); out = sys.argv[3]; npr = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    S = setup(T, phos); t0 = time.time()
    with Pool(npr, initializer=_init, initargs=(T, phos)) as pool:
        pats = [p for p in pool.imap_unordered(_filt, patterns(S), chunksize=2000) if p is not None]
        print(f"T = {T}, phos = {phos}: {len(pats)} law-feasible patterns ({time.time()-t0:.0f}s)", flush=True)
        res = []
        for i, (mono, c) in enumerate(pool.imap_unordered(_work, pats, chunksize=20)):
            if c != "0": res.append((mono, c))
            if i % 2000 == 0: print(i, len(res), f"{time.time()-t0:.0f}s", flush=True)
    print(f"nonzero universal formulas: {len(res)} ({time.time()-t0:.0f}s)")
    pickle.dump(dict(T=T, phos=phos, formulas=res), open(out, "wb"))
