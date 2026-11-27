"""Exact safe-side test of hull vertex values against the Conjecture-19 words (python-flint), fast and resumable.
Same test as casc_chain_safe.py (g(K_w(1+m) + t, 1+m) has only nonnegative coefficients for some word w), but each value
string is compiled once and evaluated directly in flint (no sympy), candidate words are tried in move-to-front order, and
results are checkpointed per chunk (casc_T{T}_chainsafe_parts/part{i}.pkl), so the run can be restarted.
Usage: casc_chain_safe2.py T hullV.pkl [nproc] ;  then  casc_chain_safe2.py T hullV.pkl collect"""
import sys, os, pickle, time, glob, sympy as sp, flint
from multiprocessing import Pool
from casc_grammar2 import words, ev
T = int(sys.argv[1]); VP = sys.argv[2]; ARG = sys.argv[3] if len(sys.argv) > 3 else "2"
PD = f"casc_T{T}_chainsafe_parts"; CH = 10000
WORDS = words(T)
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); G = ctx.gens(); t = G[T]
NS = {f"n{i}": 1 + G[i] for i in range(T)}
N = sp.symbols(f"n0:{T}")
KS = [eval(str(sp.expand(ev(w, list(N)))).replace("^", "**"), {}, dict(NS)) for w in WORDS]
order = list(range(len(WORDS)))
def work(k):
    code = compile(k, "<v>", "eval")
    for pos, j in enumerate(order):
        env = dict(NS); env["W"] = KS[j] + t
        p = eval(code, {}, env)
        if not isinstance(p, flint.fmpz_mpoly): p = p + 0 * t
        if all(c >= 0 for c in p.coeffs()):
            order.insert(0, order.pop(pos)); return k, j
    return k, None
if __name__ == "__main__":
    V = sorted(pickle.load(open(VP, "rb")))
    os.makedirs(PD, exist_ok=True); nch = (len(V) + CH - 1) // CH
    if ARG == "collect":
        cnt = {}; rest = []; done = 0
        for f in sorted(glob.glob(f"{PD}/part*.pkl")):
            r = pickle.load(open(f, "rb")); done += len(r)
            for k, j in r:
                cnt[j] = cnt.get(j, 0) + 1
                if j is None: rest.append(k)
        print(f"T = {T}: {done} of {len(V)} values tested ({len(glob.glob(PD + '/part*.pkl'))}/{nch} chunks)")
        print("settled by word:", {(" ".join(WORDS[j]) if j is not None else None): c for j, c in sorted(cnt.items(), key=lambda x: -x[1])})
        print(f"remaining {len(rest)}")
        pickle.dump((WORDS, rest, cnt), open(VP.replace("_hullV.pkl", "_chainsafe.pkl"), "wb")); sys.exit()
    NP = int(ARG); t0 = time.time()
    print(f"T = {T}: {len(V)} vertex values; {len(WORDS)} words; {nch} chunks", flush=True)
    with Pool(NP) as pool:
        for c in range(nch):
            fn = f"{PD}/part{c:04d}.pkl"
            if os.path.exists(fn): continue
            r = pool.map(work, V[c * CH:(c + 1) * CH], chunksize=200)
            pickle.dump(r, open(fn + ".tmp", "wb")); os.replace(fn + ".tmp", fn)
            print(c, sum(1 for _, j in r if j is None), f"{time.time()-t0:.0f}s", flush=True)
    print("done", f"{time.time()-t0:.0f}s")
