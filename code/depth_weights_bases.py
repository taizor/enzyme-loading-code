"""Fastest check of Lemma 44: enumerate the BASES among the restricted columns (species columns of the target variables
and their distinct enzyme columns) by depth-first search with incremental independence, then attribute each basis to
exponent vectors c (enzyme column E -> one of the target variables owning E).  Same output as depth_weights_fast.py.
Usage: depth_weights_bases.py T"""
import sys, pickle, collections, itertools
T = int(sys.argv[1]); MECH = pickle.load(open(f"mech_transfer_T{T}.pkl", "rb")); D = T + 2
from depth_weights_fast_lib import species, enzyme, depths, NODES_OF
NODES = NODES_OF(T); IDX = {v: i for i, v in enumerate(NODES)}; n = len(NODES)
def add(state, col):
    par, par_p, unb = state
    par = par[:]; par_p = par_p[:]; unb = unb[:]
    def find(a):
        p = 0
        while par[a] != a: p ^= par_p[a]; a = par[a]
        return a, p
    if len(col) == 1:
        r, _ = find(IDX[col[0]])
        if unb[r]: return None
        unb[r] = True; return (par, par_p, unb)
    (ra, pa), (rb, pb) = find(IDX[col[0]]), find(IDX[col[1]])
    if ra == rb:
        if pa != pb or unb[ra]: return None     # even cycle, or a second unbalanced element
        unb[ra] = True; return (par, par_p, unb)
    if unb[ra] and unb[rb]: return None
    par[ra] = rb; par_p[ra] = pa ^ pb ^ 1; unb[rb] = unb[ra] or unb[rb]; return (par, par_p, unb)
tot_bad = 0
for word, M in MECH.items():
    tgt = [("u", None) if k == "u" else (k, 0) for k, l in M["E0"]] + [(k, t) for t, k in enumerate(M["mids"], 1)] + [(k, T - 1) for k, l in M["EL"]]
    dv = depths(tgt, T)
    cols = []   # (key, nodes, owners)
    for i, v in enumerate(tgt):
        if v[0] != "u": cols.append((("S", i), species(v), (i,)))
    enz = collections.defaultdict(list)
    for i, v in enumerate(tgt):
        e = enzyme(v)
        if e: enz[e].append(i)
    for e, own in enz.items(): cols.append((("E", e[0]), e[1], tuple(own)))
    bases = []
    def dfs(j, st, chosen):
        if len(chosen) == D: bases.append(chosen[:]); return
        if len(cols) - j < D - len(chosen): return
        s2 = add(st, cols[j][1])
        if s2 is not None: chosen.append(j); dfs(j + 1, s2, chosen); chosen.pop()
        dfs(j + 1, st, chosen)
    dfs(0, (list(range(n)), [0] * n, [False] * n), [])
    cap = [1 if v[0] in ("u", "X") else 2 for v in tgt]
    comps = set()
    for B in bases:
        base = [0] * len(tgt); enzc = []
        for j in B:
            key, _, own = cols[j]
            if key[0] == "S": base[own[0]] += 1
            else: enzc.append(own)
        for pick in itertools.product(*enzc):
            c = base[:]
            for i in pick: c[i] += 1
            if all(ci <= k for ci, k in zip(c, cap)) and len(set(pick)) == len(pick): comps.add(tuple(c))
    t1 = tuple([1] * len(tgt)); assert t1 in comps; comps.discard(t1)
    gaps = [sum(dv[v] * (k - 1) for v, k in zip(tgt, c)) for c in comps]
    bad = sum(g <= 0 for g in gaps); tot_bad += bad
    print(f"{word:26s} bases {len(bases):6d} competitors {len(comps):6d}  min gap {min(gaps)}  bad {bad}", flush=True)
print("TOTAL BAD", tot_bad)
