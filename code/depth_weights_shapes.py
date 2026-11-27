"""Lemma 44 on EVERY target of the letter-rule shape (not only critical words): X on tier p, u_E1 iff p > 0 (else X_0, KX_0),
each tier t < p KX or PX, tiers p < t < T-1 KX, tier T-1 KX and PX (for p = T-1: X and PX).  Usage: depth_weights_shapes.py Tmax"""
import sys, itertools, collections, subprocess
Tmax = int(sys.argv[1])
from depth_weights_fast_lib import species, enzyme, depths, NODES_OF
def check(tgt, T):
    D = T + 2; NODES = NODES_OF(T); IDX = {v: i for i, v in enumerate(NODES)}; n = len(NODES)
    def add(state, col):
        par, pp, unb = state; par = par[:]; pp = pp[:]; unb = unb[:]
        def find(a):
            p = 0
            while par[a] != a: p ^= pp[a]; a = par[a]
            return a, p
        if len(col) == 1:
            r, _ = find(IDX[col[0]])
            if unb[r]: return None
            unb[r] = True; return (par, pp, unb)
        (ra, pa), (rb, pb) = find(IDX[col[0]]), find(IDX[col[1]])
        if ra == rb:
            if pa != pb or unb[ra]: return None
            unb[ra] = True; return (par, pp, unb)
        if unb[ra] and unb[rb]: return None
        par[ra] = rb; pp[ra] = pa ^ pb ^ 1; unb[rb] = unb[ra] or unb[rb]; return (par, pp, unb)
    dv = depths(tgt, T); cols = []
    for i, v in enumerate(tgt):
        if v[0] != "u": cols.append((("S", i), species(v), (i,)))
    enz = collections.defaultdict(list)
    for i, v in enumerate(tgt):
        e = enzyme(v)
        if e: enz[e].append(i)
    for e, own in enz.items(): cols.append((("E", e[0]), e[1], tuple(own)))
    cap = [1 if v[0] in ("u", "X") else 2 for v in tgt]; comps = set()
    def dfs(j, st, chosen):
        if len(chosen) == D:
            base = [0] * len(tgt); enzc = []
            for jj in chosen:
                key, _, own = cols[jj]
                if key[0] == "S": base[own[0]] += 1
                else: enzc.append(own)
            for pick in itertools.product(*enzc):
                if len(set(pick)) < len(pick): continue
                c = base[:]
                for i in pick: c[i] += 1
                if all(ci <= k for ci, k in zip(c, cap)): comps.add(tuple(c))
            return
        if len(cols) - j < D - len(chosen): return
        s2 = add(st, cols[j][1])
        if s2 is not None: chosen.append(j); dfs(j + 1, s2, chosen); chosen.pop()
        dfs(j + 1, st, chosen)
    dfs(0, (list(range(n)), [0] * n, [False] * n), [])
    t1 = tuple([1] * len(tgt)); assert t1 in comps; comps.discard(t1)
    return len(comps), min(sum(dv[v] * (k - 1) for v, k in zip(tgt, c)) for c in comps)
for T in range(2, Tmax + 1):
    nshape = 0; mg = 10 ** 9; counts = collections.Counter()
    for p in range(T):
        for left in itertools.product(("KX", "PX"), repeat=p):
            if p == 0: tgt = [("X", 0), ("KX", 0)]
            else: tgt = [("u", None)] + [(k, t) for t, k in enumerate(left)] + [("X", p)]
            tgt += [("KX", t) for t in range(p + 1, T - 1)]
            if p == T - 1: tgt += [("PX", T - 1)] if p > 0 else []
            else: tgt += [("KX", T - 1), ("PX", T - 1)]
            if p == 0 and T == 1: continue
            if len(tgt) != T + 2: continue
            nc, g = check(tgt, T); nshape += 1; mg = min(mg, g); counts[nc] += 1
    print(f"T = {T}: {nshape} target shapes, competitor counts {dict(counts)}, min gap {mg}", flush=True)
