"""Exhaustive non-chain 6-tier pipeline, resumable.  Stages (run in order, each can be re-run; finished parts are skipped):
  enum     : all non-chain patterns, fast law-feasibility filter  -> casc_T6_nc/feasible.pkl
  formulas : universal formulas in chunks of 5,000                -> casc_T6_nc/F%04d.pkl  (each with the sigma reference)
  hull     : hull vertex values per chunk (casc_hull_fast3 logic) -> casc_T6_nc/F%04d_hullV.pkl
  merge    : union of the values                                  -> casc_T6_nc/all_hullV.pkl, all_F.pkl (formulas of values)
Usage: casc_T6_nonchain.py STAGE [nproc]"""
import sys, os, pickle, time, glob, itertools, subprocess
from multiprocessing import Pool
T = 6; PH = ["P"] * T; D_ = "casc_T6_nc"; CH = 5000
os.makedirs(D_, exist_ok=True)
def is_chain(m):
    return all(len([v for v in m if v[0] != "u" and v[1] == t]) == 1 for t in range(1, T - 1))
_F = None
def _finit():
    global _F
    from casc_univ import setup
    from casc_fastfeas import Feas
    _F = Feas(setup(T, PH), seed=os.getpid())
def _fchk(batch): return [m for m in batch if not is_chain(m) and _F(m)]
def batches(it, n):
    b = []
    for x in it:
        b.append(x)
        if len(b) == n: yield b; b = []
    if b: yield b
if __name__ == "__main__":
    st = sys.argv[1]; NP = int(sys.argv[2]) if len(sys.argv) > 2 else 2; t0 = time.time()
    if st == "enum":
        from casc_univ import setup, patterns
        S = setup(T, PH); out = []; n = 0
        with Pool(NP, initializer=_finit) as pool:
            for i, r in enumerate(pool.imap(_fchk, batches(patterns(S), 20000), chunksize=1)):
                out += r
                if i % 100 == 0: print(f"{(i + 1) * 20000} patterns, {len(out)} feasible non-chain ({time.time()-t0:.0f}s)", flush=True)
        pickle.dump(out, open(f"{D_}/feasible.pkl", "wb")); print(f"done: {len(out)} feasible non-chain patterns ({time.time()-t0:.0f}s)")
    elif st == "formulas":
        import casc_univ_se as U
        from casc_univ import setup
        P = pickle.load(open(f"{D_}/feasible.pkl", "rb")); S = setup(T, PH)
        sig = [tuple(("u", E) for E in us) + (("X", T - 1, 1),) for us in itertools.combinations(S["enz"], S["D"] - 1)]
        with Pool(NP, initializer=U._init, initargs=(T, PH)) as pool:
            sigF = [r for r in pool.map(U._work, sig) if r[1] != "0"]
            for c in range((len(P) + CH - 1) // CH):
                fn = f"{D_}/F{c:04d}.pkl"
                if os.path.exists(fn): continue
                F = [r for r in pool.imap_unordered(U._work, P[c * CH:(c + 1) * CH], chunksize=20) if r[1] != "0"]
                pickle.dump(dict(T=T, phos=PH, formulas=F + sigF), open(fn + ".tmp", "wb")); os.replace(fn + ".tmp", fn)
                print(c, len(F), f"{time.time()-t0:.0f}s", flush=True)
        print("formulas done")
    elif st == "hull":
        for fn in sorted(glob.glob(f"{D_}/F[0-9][0-9][0-9][0-9].pkl")):
            out = fn.replace(".pkl", "_hullV.pkl")
            if os.path.exists(out): continue
            r = subprocess.run(["python3", "casc_hull_fast3.py", fn, str(NP)], capture_output=True, text=True)
            print(fn, r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-300:], f"{time.time()-t0:.0f}s", flush=True)
        print("hull done")
    elif st == "merge":
        V = {}; FF = []; off = 0
        for fn in sorted(glob.glob(f"{D_}/F[0-9][0-9][0-9][0-9].pkl")):
            F = pickle.load(open(fn, "rb"))["formulas"]; H = pickle.load(open(fn.replace(".pkl", "_hullV.pkl"), "rb"))
            for k, ids in H.items(): V.setdefault(k, []).extend(i + off for i in ids)
            FF += F; off += len(F)
        pickle.dump(V, open(f"{D_}/all_hullV.pkl", "wb")); pickle.dump(dict(T=T, phos=PH, formulas=FF), open(f"{D_}/all_F.pkl", "wb"))
        print(f"merged: {off} formulas (incl. repeated sigma references), {len(V)} distinct values")
