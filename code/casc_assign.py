"""Universal formulas for any phosphatase assignment, with the fast law-feasibility filter (casc_fastfeas.Feas, checked
against the exact law_feasible on a random subsample).  Usage: casc_assign.py T phos(e.g. P,Q,R,P) out.pkl [nproc]"""
import sys, os, pickle, time, random
from multiprocessing import Pool
import casc_univ_se as U
from casc_univ import setup, patterns, law_feasible
T = int(sys.argv[1]); PH = sys.argv[2].split(","); OUT = sys.argv[3]; NP = int(sys.argv[4]) if len(sys.argv) > 4 else 2
_F = None
def _finit():
    global _F
    from casc_fastfeas import Feas
    _F = Feas(setup(T, PH), seed=os.getpid())
def _chk(b): return [m for m in b if _F(m)]
def batches(it, n):
    b = []
    for x in it:
        b.append(x)
        if len(b) == n: yield b; b = []
    if b: yield b
if __name__ == "__main__":
    S = setup(T, PH); t0 = time.time(); feas = []; raw = 0; samp = []
    random.seed(3)
    with Pool(NP, initializer=_finit) as pool:
        for b, r in zip(batches(patterns(S), 20000), pool.imap(_chk, batches(patterns(S), 20000), chunksize=1)):
            raw += len(b); feas += r; samp += random.sample(b, min(20, len(b)))
    fs = set(feas); dis = sum((m in fs) != (len(m) == S["D"] and law_feasible(S, m)) for m in samp)
    print(f"T = {T}, phos = {PH}: {raw} raw patterns, {len(feas)} law-feasible; check vs exact on {len(samp)} random: {dis} disagreements ({time.time()-t0:.0f}s)", flush=True)
    with Pool(NP, initializer=U._init, initargs=(T, PH)) as pool:
        F = [r for r in pool.imap_unordered(U._work, feas, chunksize=20) if r[1] != "0"]
    print(f"nonzero universal formulas: {len(F)} ({time.time()-t0:.0f}s)")
    pickle.dump(dict(T=T, phos=PH, formulas=F), open(OUT, "wb"))
