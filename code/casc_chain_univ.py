"""Universal formulas of CHAIN patterns only (exactly one non-enzyme species, multiplicity 1, in every middle tier
1..T-2), plus the sigma-reference patterns (D-1 distinct enzyme u's x X_{T-1}).  Same engine as casc_univ_se.py.
Usage: python3 casc_chain_univ.py T out.pkl [nproc]"""
import sys, pickle, itertools, time
from multiprocessing import Pool
import casc_univ_se as U
from casc_univ import setup, law_feasible, partitions
def chain_patterns(S):
    T = S["T"]; D = S["D"]
    ends = [("u", E) for E in S["enz"]] + [ty for ty in S["types"] if ty[1] in (0, T - 1)]
    mids = [[(k, t, 1) for k in ("X", "KX", "PX")] for t in range(1, T - 1)]
    r = D - (T - 2)
    for mid in itertools.product(*mids):
        for combo in itertools.combinations_with_replacement(range(len(ends)), r):
            cnt = {}
            for i in combo: cnt[i] = cnt.get(i, 0) + 1
            per = []
            for i, k in cnt.items():
                ty = ends[i]; mx = 1 if ty[0] in ("u", "X") else 2
                per.append([(ty, part) for part in partitions(k, mx)])
            for choice in itertools.product(*per):
                mono = list(mid)
                for ty, part in choice:
                    if ty[0] == "u": mono += [ty] * part[0]
                    else:
                        for lab, mult in enumerate(part, 1): mono += [(ty[0], ty[1], lab)] * mult
                yield tuple(mono)
    for us in itertools.combinations(S["enz"], D - 1):
        yield tuple(("u", E) for E in us) + (("X", T - 1, 1),)
if __name__ == "__main__":
    T = int(sys.argv[1]); out = sys.argv[2]; npr = int(sys.argv[3]) if len(sys.argv) > 3 else 2; phos = ["P"] * T
    S = setup(T, phos); t0 = time.time()
    with Pool(npr, initializer=U._init, initargs=(T, phos)) as pool:
        raw = list(dict.fromkeys(chain_patterns(S)))
        print(f"T = {T}: {len(raw)} raw chain patterns ({time.time()-t0:.0f}s)", flush=True)
        pats = [p for p in pool.imap_unordered(U._filt, raw, chunksize=500) if p is not None]
        print(f"   {len(pats)} law-feasible ({time.time()-t0:.0f}s)", flush=True)
        res = []
        for i, (mono, c) in enumerate(pool.imap_unordered(U._work, pats, chunksize=10)):
            if c != "0": res.append((mono, c))
            if i % 1000 == 0: print(i, len(res), f"{time.time()-t0:.0f}s", flush=True)
    print(f"nonzero chain formulas: {len(res)} ({time.time()-t0:.0f}s)")
    pickle.dump(dict(T=T, phos=phos, formulas=res), open(out, "wb"))
