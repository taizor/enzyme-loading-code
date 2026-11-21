"""Competitor test of Conjecture 64 for every T via the depth weights of Lemma 44.
Law graph of K and P on every tier: nodes K, P, U_0..U_L.  X_t: half-edge at U_t.  C0_t: edge U_t - U_{t-1} (t > 0) or
U_0 - K (t = 0), enzyme half-edge at U_{t-1} (K).  C1_t: edge U_t - K, enzyme K.  FC_t: edge U_t - P, enzyme P.
(1) For every canonical target (ksp_start_corners.py specs) the species columns form a spanning tree rooted at the X tier
    (one half-edge), T = 3..Tmax.
(2) Brute force for T <= Tbf: every monomial in the target variables whose law columns can form a basis (each variable
    omitted / species column / enzyme column / both) weighs at least 1 less than the target under weights -delta(v).
Usage: ksp_depth.py Tmax Tbf"""
import sys, itertools, collections
import numpy as np
def targets(T):
    """canonical target specs of ksp_start_corners.py, generated directly (no forms needed)"""
    L = T - 1; specs = []
    for i in range(L):
        base = ["C0"] * T; base[i] = "X"; specs.append((base, L - 1, L) if i == 0 else (base, L, L - 1))
    if T % 2 == 1: specs.append((["C0"] * L + ["X"], L, L - 1))
    else:
        specs.append((["FC"] + ["C0"] * (T - 2) + ["X"], L - 2, L))
        specs.append((["FC", "FC"] + ["C0"] * (T - 3) + ["X"], L - 1, L))
    for base, k, f in specs:
        yield f"{','.join(base)};{k};{f}", [(base[t], t) for t in range(T)] + [("C1", k), ("FC", f)]
def edge(v):
    kind, t = v
    U = lambda s: f"U{s}"
    if kind == "X": return (U(t), None)                         # half-edge
    if kind == "C0": return (U(t), U(t - 1) if t > 0 else "K")  # (tier end, enzyme end)
    if kind == "C1": return (U(t), "K")
    return (U(t), "P")
def tree_depths(T, vs):
    nodes = ["K", "P"] + [f"U{t}" for t in range(T)]
    halfs = [v for v in vs if edge(v)[1] is None]
    if len(halfs) != 1: return None
    root = edge(halfs[0])[0]; adj = collections.defaultdict(list)
    for v in vs:
        a, b = edge(v)
        if b is not None: adj[a].append((b, v)); adj[b].append((a, v))
    depth = {root: 0}; dv = {halfs[0]: 0}; stack = [root]; nedge = 0
    while stack:
        x = stack.pop()
        for y, v in adj[x]:
            if v in dv: continue
            if y in depth: return None                          # cycle
            depth[y] = depth[x] + 1; dv[v] = depth[y]; stack.append(y)
    if set(depth) != set(nodes) or len(dv) != len(vs): return None
    return dv
def cols(T, v):
    idx = {"K": 0, "P": 1, **{f"U{t}": 2 + t for t in range(T)}}
    a, b = edge(v); s = np.zeros(T + 2, int); s[idx[a]] = 1
    if b is None: return [s]
    s[idx[b]] += 1; e = np.zeros(T + 2, int); e[idx[b]] = 1
    return [s, e]
if __name__ == "__main__":
    Tmax, Tbf = int(sys.argv[1]), int(sys.argv[2]); allok = True
    for T in range(3, Tmax + 1):
        bad = [spec for spec, vs in targets(T) if tree_depths(T, vs) is None]
        allok &= not bad
        if T <= 12 or bad or T == Tmax: print(f"T = {T}: rooted spanning trees for all targets: {not bad}", flush=True)
    for T in range(3, Tbf + 1):
        worst = None; ncomp = 0
        for spec, vs in targets(T):
            dv = tree_depths(T, vs); C = [cols(T, v) for v in vs]
            opts = [[()] + [(j,) for j in range(len(c))] + ([(0, 1)] if len(c) == 2 else []) for c in C]
            seen = set()
            for ch in itertools.product(*opts):
                if sum(len(x) for x in ch) != T + 2: continue
                cvec = tuple(len(x) for x in ch)
                if cvec in seen or all(x == 1 for x in cvec): continue
                M = np.array([C[i][j] for i, x in enumerate(ch) for j in x]).T
                if round(abs(np.linalg.det(M))) == 0: continue
                seen.add(cvec)
            for cvec in seen:
                gap = sum(dv[v] * (c - 1) for v, c in zip(vs, cvec)); ncomp += 1
                worst = gap if worst is None else min(worst, gap)
        allok &= worst is None or worst >= 1
        print(f"T = {T}: brute force, {ncomp} competitor monomials over all targets, smallest gap {worst}", flush=True)
    print("ALL OK" if allok else "FAILED")
