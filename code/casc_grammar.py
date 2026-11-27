"""Conjectured generation rule for the LINEAR critical forms of one phosphatase on a T-tier path.
Start v = n0; tier i (i = 1..T-1) applies a map with its size n = n_i:
  f: v -> n(v + 2)      g: v -> (n+1)(v + 2) - 2      h: v -> (n+1)(v + 1) - 2      m: v -> (n+1) v      f0: v -> n v
and d: v -> v - 1 (no tier).  Words = f^p . core . m^s with s <= 1 and cores
  C1 = [f, d],  C2 = [h] (only with s = 1),  C3 = [g, f0, d],  C4 = [g, m, f, d]   (+ optional longer cores to test).
Compares max over words with the hull thresholds W_hull from casc_hull_scan2 (where no quadratic form is critical)."""
import sys, pickle, itertools, numpy as np
MAPS = {"f": lambda v, n: n * (v + 2), "g": lambda v, n: (n + 1) * (v + 2) - 2, "h": lambda v, n: (n + 1) * (v + 1) - 2,
        "m": lambda v, n: (n + 1) * v, "f0": lambda v, n: n * v}
CORES = {"C1": ["f", "d"], "C2": ["h"], "C3": ["g", "f0", "d"], "C4": ["g", "m", "f", "d"]}
def tiers(word): return sum(1 for x in word if x != "d")
def words(T, cores=CORES):
    out = []
    for cn, core in cores.items():
        for s in (0, 1):
            if cn == "C2" and s != 1: continue
            p = T - 1 - tiers(core) - s
            if p < 0: continue
            out.append((f"f^{p}.{cn}.m^{s}", ["f"] * p + core + ["m"] * s))
    return out
def evalw(word, ns):
    v = ns[0]; i = 1
    for x in word:
        if x == "d": v = v - 1
        else: v = MAPS[x](v, ns[i]); i += 1
    return v
if __name__ == "__main__":
    import os
    cases = [(2, None), (3, "casc_T3_PPP_hullV_scan2_7.pkl"), (4, "casc_T4_PPPP_hullV_scan2_7.pkl"), (5, "casc_T5_PPPPP_hullV_scan3_4.pkl")]
    if len(sys.argv) > 1 and sys.argv[1] == "C5": CORES["C5"] = ["g", "m", "m", "f", "d"]
    for T, path in cases:
        if path is not None and not os.path.exists(path): continue
        ws = words(T); print(f"T = {T}: words", [w for w, _ in ws])
        if path is None: continue
        sc = pickle.load(open(path, "rb")); grid = sc["grid"].astype(int); Wh = sc["Wh"]
        G = np.array([max(evalw(w, g) for _, w in ws) for g in grid], float)
        rel = (G - Wh) / Wh
        print(f"   grid {len(grid)}: max over words == W_hull at {np.sum(np.abs(rel) < 1e-7)} sizes; words exceed W_hull at {np.sum(rel > 1e-7)}; "
              f"W_hull larger (quadratic/other) at {np.sum(rel < -1e-7)}")
        if np.sum(rel < -1e-7):
            idx = np.where(rel < -1e-7)[0][:5]; print("     e.g.", [tuple(grid[i]) for i in idx], [round(Wh[i], 3) for i in idx], [G[i] for i in idx])
