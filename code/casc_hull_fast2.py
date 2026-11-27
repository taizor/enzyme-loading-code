"""Vectorised hull vertex values for large cascades.  For each formula, all 2^k box corners are evaluated at once (numpy int64,
exact: small sample sizes/W) at 5 sample points -> fingerprints; distinct fingerprints are expanded symbolically once.
Usage: casc_hull_fast2.py formulas.pkl [nproc]"""
import sys, pickle, itertools, random, time, numpy as np, sympy as sp
from multiprocessing import Pool
W = sp.Symbol("W")
path = sys.argv[1]; NP = int(sys.argv[2]) if len(sys.argv) > 2 else 2
d = pickle.load(open(path, "rb")); T = d["T"]
SIG = None
for m_, c_ in d["formulas"]:
    if sum(1 for v in m_ if v[0] != "u") == 1 and any(v[0] == "X" and v[1] == T - 1 for v in m_) and len(set(v for v in m_ if v[0] == "u")) == len(m_) - 1:
        SIG = int(sp.sign(sp.sympify(c_))); break
random.seed(7)
SAMPLES = [tuple(random.randint(2, 11) for _ in range(T)) + (random.randint(13, 47),) for _ in range(5)]
def tier_of(s):
    return (int(s[1:]), "k") if s[0] == "k" else (int(s[1:].split("_")[0]), s[0])
def work(item):
    i, (m, cs) = item
    c = SIG * sp.sympify(cs); xs = sorted([x for x in c.free_symbols if x != W], key=str)
    f = sp.lambdify([W] + xs, c, "numpy")
    kinds = [tier_of(str(x)) for x in xs]; k = len(xs)
    corners = np.array(list(itertools.product((0, 1), repeat=k)), dtype=np.int64).reshape(-1, k) if k else np.zeros((1, 0), dtype=np.int64)
    keys = []
    for smp in SAMPLES:
        ns, Wv = smp[:T], smp[T]
        lo = np.array([(-1 if kk == "q" else 0) for (t, kk) in kinds], dtype=np.int64)
        hi = np.array([(ns[t] - 1 if kk == "q" else ns[t]) for (t, kk) in kinds], dtype=np.int64)
        vals = lo + corners * (hi - lo) if k else np.zeros((1, 0), dtype=np.int64)
        out = f(np.int64(Wv), *vals.T) if k else f(np.int64(Wv))
        keys.append(np.broadcast_to(np.asarray(out, dtype=np.int64), (len(corners),)))
    K = np.stack(keys, 1)
    uniq, first = np.unique(K, axis=0, return_index=True)
    return i, [(tuple(int(v) for v in row), tuple(int(b) for b in corners[j])) for row, j in zip(uniq, first)]
if __name__ == "__main__":
    t0 = time.time(); F = d["formulas"]; fp = {}
    with Pool(NP) as pool:
        for cnt, (i, lst) in enumerate(pool.imap_unordered(work, list(enumerate(F)), chunksize=50)):
            for key, corner in lst:
                if key not in fp: fp[key] = (i, corner, set())
                fp[key][2].add(i)
            if cnt % 5000 == 0: print(cnt, len(fp), f"{time.time()-t0:.0f}s", flush=True)
    print(f"{len(F)} formulas; distinct vertex fingerprints: {len(fp)} ({time.time()-t0:.0f}s)", flush=True)
    nsym = sp.symbols(f"n0:{T}", positive=True)
    def sym(item):
        key, (i, corner, ids) = item
        c = SIG * sp.sympify(F[i][1]); xs = sorted([x for x in c.free_symbols if x != W], key=str)
        vals = [((-1, nsym[tier_of(str(x))[0]] - 1) if tier_of(str(x))[1] == "q" else (0, nsym[tier_of(str(x))[0]]))[b] for x, b in zip(xs, corner)]
        return str(sp.expand(c.subs(dict(zip(xs, vals))))), sorted(ids)
    V = {}
    with Pool(NP) as pool:
        for g, ids in pool.imap_unordered(sym, list(fp.items()), chunksize=50):
            V.setdefault(g, set()).update(ids)
    print(f"distinct symbolic vertex values: {len(V)} ({time.time()-t0:.0f}s)")
    pickle.dump({g: sorted(ids) for g, ids in V.items()}, open(path.replace(".pkl", "_hullV.pkl"), "wb"))
