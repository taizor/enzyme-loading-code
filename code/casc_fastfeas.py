"""Fast law-feasibility test (equivalent to casc_univ.law_feasible with probability 1): column i of the D x D matrix is
a_i * law(own species) + b_i * law(its enzyme) with random a_i, b_i (u's: the enzyme's law vector).  By multilinearity the
determinant is the sum over own/enzyme choices; choices that reuse an enzyme (or a species) have two equal columns and drop
out, so det != 0 for generic a, b  <=>  some choice of distinct columns has independent law vectors.
Two independent random draws must agree (otherwise the pattern is re-tested with exact law_feasible)."""
import numpy as np
from casc_univ import lawvec, enzyme_of, law_feasible
class Feas:
    def __init__(self, S, seed=1):
        self.S = S; self.rng = np.random.default_rng(seed); self.cache = {}
    def lv(self, key):
        if key not in self.cache:
            S = self.S
            self.cache[key] = np.array(lawvec(S, "enz", name=key[1]) if key[0] == "E" else lawvec(S, key[0], key[1]), float).ravel()
        return self.cache[key]
    def det(self, mono):
        cols = []
        for v in mono:
            if v[0] == "u": cols.append(self.lv(("E", v[1]))); continue
            E = enzyme_of(self.S, v[0], v[1]); c = self.rng.uniform(0.5, 2.0) * self.lv((v[0], v[1]))
            if E: c = c + self.rng.uniform(0.5, 2.0) * self.lv(("E", E))
            cols.append(c)
        return abs(np.linalg.det(np.array(cols)))
    def __call__(self, mono):
        if len(mono) != self.S["D"]: return False
        d1 = self.det(mono) > 1e-9; d2 = self.det(mono) > 1e-9
        if d1 == d2: return d1
        return law_feasible(self.S, mono)
if __name__ == "__main__":
    import pickle, random, time, itertools
    from casc_univ import setup, patterns
    for T in (3, 4):
        S = setup(T, ["P"] * T); f = Feas(S); t0 = time.time(); a = b = 0; dis = 0
        for p in patterns(S):
            x = f(p); y = len(p) == S["D"] and law_feasible(S, p); dis += x != y; a += x
        print(f"T = {T}: fast {a} feasible, disagreements with law_feasible: {dis} ({time.time()-t0:.0f}s)")
