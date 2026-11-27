"""Universal formulas for K and P sharing from the matchable patterns of kshare_gen (no raw enumeration).
Set KS_PH (e.g. "P,P,P,P").  Usage: KS_PH=... ksp_univ_gen.py T "S" out.pkl [nproc]"""
import sys, pickle, time
from multiprocessing import Pool
import kshare_univ as U, kshare_gen as GEN
if __name__ == "__main__":
    T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}; out = sys.argv[3]; NP = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    t0 = time.time(); Sx = U.setup(T, S); pats = list(GEN.gen(Sx)); print(f"{len(pats)} matchable patterns ({time.time()-t0:.0f}s)", flush=True)
    with Pool(NP, initializer=U._init, initargs=(T, S)) as pool:
        keep = [p for p in pool.imap_unordered(U._screen, pats, chunksize=500) if p is not None]
        print(f"{len(keep)} numerically nonzero ({time.time()-t0:.0f}s)", flush=True)
        res = []
        for i, r in enumerate(pool.imap_unordered(U._sym, keep, chunksize=20)):
            res.append(r)
            if i % 2000 == 0: print(f"   {i} symbolic ({time.time()-t0:.0f}s)", flush=True)
    res = [(m, c) for m, c in res if c != "0"]
    print(f"{len(res)} symbolic nonzero formulas ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(dict(T=T, S=sorted(S), kin=Sx["kin"], m=Sx["m"], formulas=res), open(out, "wb"))
