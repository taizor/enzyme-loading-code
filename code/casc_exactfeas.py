"""Deterministic law-feasibility (same test as casc_univ.law_feasible, vectorised): all own/enzyme choices at once,
duplicates removed, batch determinant of the 0/1 law matrices (|det| is an integer; > 0.5 decides).
Usage: casc_exactfeas.py  -> recounts all 6-tier patterns (chain and non-chain) and compares with the fast filter's sets."""
import numpy as np, itertools, pickle, time
from casc_univ import lawvec, enzyme_of
class ExactFeas:
    def __init__(self, S): self.S = S; self.cache = {}
    def lv(self, key):
        if key not in self.cache:
            S = self.S
            self.cache[key] = np.array(lawvec(S, "enz", name=key[1]) if key[0] == "E" else lawvec(S, key[0], key[1]), float).ravel()
        return self.cache[key]
    def __call__(self, mono):
        if len(mono) != self.S["D"]: return False
        opts = []
        for v in mono:
            if v[0] == "u": opts.append([("E", v[1])])
            else:
                E = enzyme_of(self.S, v[0], v[1]); opts.append([(v[0], v[1], v[2])] + ([("E", E)] if E else []))
        chs = [ch for ch in itertools.product(*opts) if len(set(ch)) == len(ch)]
        if not chs: return False
        A = np.array([[self.lv(c if c[0] == "E" else (c[0], c[1])) for c in ch] for ch in chs])
        return bool(np.any(np.abs(np.linalg.det(A)) > 0.5))
_F = None
def _init():
    global _F
    from casc_univ import setup
    _F = ExactFeas(setup(6, ["P"] * 6))
def _chk(b): return [m for m in b if _F(m)]
if __name__ == "__main__":
    from multiprocessing import Pool
    from casc_univ import setup, patterns
    from casc_T6_nonchain import is_chain, batches
    t0 = time.time(); S = setup(6, ["P"] * 6); out = []
    with Pool(2, initializer=_init) as pool:
        for i, r in enumerate(pool.imap(_chk, batches(patterns(S), 20000), chunksize=1)):
            out += r
            if i % 200 == 0: print(i, len(out), f"{time.time()-t0:.0f}s", flush=True)
    ch = [m for m in out if is_chain(m)]; nc = [m for m in out if not is_chain(m)]
    fast = set(pickle.load(open("casc_T6_nc/feasible.pkl", "rb")))
    print(f"exact: {len(out)} feasible = {len(ch)} chain + {len(nc)} non-chain; fast non-chain set {len(fast)}; "
          f"exact-not-fast {sum(1 for m in nc if m not in fast)}; fast-not-exact {len(fast - set(nc))} ({time.time()-t0:.0f}s)")
