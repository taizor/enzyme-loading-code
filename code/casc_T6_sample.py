"""Random sample of NON-chain 6-tier patterns (reservoir sampling over casc_univ.patterns), law-feasibility filter and
universal formulas (casc_univ_se engine).  Usage: casc_T6_sample.py K out.pkl [nproc] [seed]"""
import sys, random, pickle, time
from multiprocessing import Pool
import casc_univ_se as U
from casc_univ import setup, patterns
T = 6; phos = ["P"] * T
K = int(sys.argv[1]); out = sys.argv[2]; NP = int(sys.argv[3]) if len(sys.argv) > 3 else 2; random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 11)
def is_chain(m):
    for t in range(1, T - 1):
        sp_ = [v for v in m if v[0] != "u" and v[1] == t]
        if len(sp_) != 1: return False
    return True
if __name__ == "__main__":
    S = setup(T, phos); t0 = time.time(); res = []; seen = 0
    for m in patterns(S):
        if is_chain(m): continue
        seen += 1
        if len(res) < K: res.append(m)
        else:
            j = random.randrange(seen)
            if j < K: res[j] = m
    print(f"non-chain raw patterns: {seen}; sampled {len(res)} ({time.time()-t0:.0f}s)", flush=True)
    with Pool(NP, initializer=U._init, initargs=(T, phos)) as pool:
        pats = [p for p in pool.imap_unordered(U._filt, res, chunksize=500) if p is not None]
        print(f"   {len(pats)} law-feasible ({time.time()-t0:.0f}s)", flush=True)
        F = [(m, c) for m, c in pool.imap_unordered(U._work, pats, chunksize=10) if c != "0"]
    # sigma reference (needed by the hull code): D-1 enzyme u's x X_{T-1}
    import itertools
    with Pool(1, initializer=U._init, initargs=(T, phos)) as pool:
        for us in itertools.combinations(S["enz"], S["D"] - 1):
            r = pool.apply(U._work, ((tuple(("u", E) for E in us) + (("X", T - 1, 1),)),))
            if r[1] != "0": F.append(r)
    print(f"nonzero formulas: {len(F)} ({time.time()-t0:.0f}s)")
    pickle.dump(dict(T=T, phos=phos, formulas=F), open(out, "wb"))
