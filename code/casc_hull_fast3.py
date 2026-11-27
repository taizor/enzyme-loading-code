"""Resumable version of casc_hull_fast2: stage 1 (fingerprints) is saved; stage 2 groups vertices by formula, parses each
formula once with symengine and substitutes all its corners, with checkpoints.  Output <pkl>_hullV.pkl (sympy-str keys).
Usage: casc_hull_fast3.py formulas.pkl [nproc]"""
import sys, os, pickle, itertools, random, time, numpy as np, sympy as sp, symengine as se
from multiprocessing import Pool
path = sys.argv[1]; NP = int(sys.argv[2]) if len(sys.argv) > 2 else 2
FP = path.replace(".pkl", "_fp.pkl"); CK = path.replace(".pkl", "_hullV_ckpt.pkl")
import casc_hull_fast2 as H2          # reuses SAMPLES, SIG, tier_of, work (stage 1)
T = H2.T; F = H2.d["formulas"]; SIG = H2.SIG
def stage2(item):
    i, corners = item
    c = se.sympify(F[i][1]) * SIG
    xs = sorted([x for x in c.free_symbols if str(x) != "W"], key=str)
    nsym = [se.Symbol(f"n{t}") for t in range(T)]
    out = []
    for corner in corners:
        sub = {}
        for x, b in zip(xs, corner):
            t, k = H2.tier_of(str(x)); lo, hi = ((-1, nsym[t] - 1) if k == "q" else (0, nsym[t]))
            sub[x] = hi if b else lo
        out.append((corner, str(se.expand(c.subs(sub)))))
    return i, out
if __name__ == "__main__":
    t0 = time.time()
    if os.path.exists(FP): fp = pickle.load(open(FP, "rb")); print("loaded fingerprints", len(fp), flush=True)
    else:
        fp = {}
        with Pool(NP) as pool:
            for cnt, (i, lst) in enumerate(pool.imap_unordered(H2.work, list(enumerate(F)), chunksize=50)):
                for key, corner in lst:
                    if key not in fp: fp[key] = (i, corner, set())
                    fp[key][2].add(i)
        pickle.dump(fp, open(FP, "wb")); print(f"fingerprints {len(fp)} ({time.time()-t0:.0f}s)", flush=True)
    byf = {}
    for key, (i, corner, ids) in fp.items(): byf.setdefault(i, []).append((key, corner, ids))
    done = pickle.load(open(CK, "rb")) if os.path.exists(CK) else {}
    todo = [(i, [c for _, c, _ in lst]) for i, lst in byf.items() if i not in done]
    print(f"stage 2: {len(byf)} formulas carry vertices; {len(done)} done; {len(todo)} to do", flush=True)
    with Pool(NP) as pool:
        for cnt, (i, out) in enumerate(pool.imap_unordered(stage2, todo, chunksize=20)):
            done[i] = out
            if cnt % 2000 == 0:
                pickle.dump(done, open(CK, "wb")); print(cnt, f"{time.time()-t0:.0f}s", flush=True)
    pickle.dump(done, open(CK, "wb"))
    V = {}
    for i, lst in byf.items():
        cmap = dict(done[i])
        for key, corner, ids in lst:
            g = cmap[corner]
            V.setdefault(g, set()).update(ids)
    print(f"distinct symbolic vertex values: {len(V)} ({time.time()-t0:.0f}s)")
    pickle.dump({g: sorted(ids) for g, ids in V.items()}, open(path.replace(".pkl", "_hullV.pkl"), "wb"))
