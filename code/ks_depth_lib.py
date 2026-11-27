import collections, itertools
import kshare_univ as U
def support(vec): return tuple(j for j, x in enumerate(vec) if x)
def species_col(Sx, v): return support(U.law(Sx, v))
def carrier_col(Sx, v):
    c = U.carrier(Sx, v)
    return None if c is None else (("E", c), support(U.law(Sx, ("u", c))))
def check(Sx, tgt):
    NL = Sx['D']
    # rooted spanning forest?
    cols = [species_col(Sx, v) for v in tgt]
    if any(len(c) not in (1, 2) for c in cols): return "bad column"
    par = list(range(NL)); roots = collections.Counter()
    def find(x):
        while par[x] != x: x = par[x]
        return x
    for c in cols:
        if len(c) == 2:
            ra, rb = find(c[0]), find(c[1])
            if ra == rb: return "cycle"
            par[ra] = rb
    for c in cols:
        if len(c) == 1: roots[find(c[0])] += 1
    if any(roots[find(x)] != 1 for x in range(NL)): return "not rooted"
    # depths
    half = [i for i, c in enumerate(cols) if len(c) == 1]; edges = [i for i, c in enumerate(cols) if len(c) == 2]
    dist = {cols[i][0]: 0 for i in half}; dv = {i: 0 for i in half}; q = collections.deque(dist)
    while q:
        x = q.popleft()
        for e in edges:
            if e in dv: continue
            p_, r_ = cols[e]
            if p_ == x and r_ not in dist: dist[r_] = dist[x] + 1; dv[e] = dist[r_]; q.append(r_)
            elif r_ == x and p_ not in dist: dist[p_] = dist[x] + 1; dv[e] = dist[p_]; q.append(p_)
    # bases among the target columns
    allc = []
    for i, v in enumerate(tgt):
        allc.append((("S", i), cols[i], (i,)))
    car = collections.defaultdict(list)
    for i, v in enumerate(tgt):
        cc = carrier_col(Sx, v)
        if cc: car[cc].append(i)
    for (key, sup), own in car.items(): allc.append((key, sup, tuple(own)))
    comps = set()
    def add(st, col):
        par_, pp, unb = [list(x) for x in st]
        def fd(x):
            p = 0
            while par_[x] != x: p ^= pp[x]; x = par_[x]
            return x, p
        if len(col) == 1:
            r, _ = fd(col[0])
            if unb[r]: return None
            unb[r] = True; return (par_, pp, unb)
        (ra, pa), (rb, pb) = fd(col[0]), fd(col[1])
        if ra == rb:
            if pa != pb or unb[ra]: return None
            unb[ra] = True; return (par_, pp, unb)
        if unb[ra] and unb[rb]: return None
        par_[ra] = rb; pp[ra] = pa ^ pb ^ 1; unb[rb] = unb[ra] or unb[rb]; return (par_, pp, unb)
    cap = [1 if v[0] in ("u", "X") else 2 for v in tgt]
    def dfs(j, st, chosen):
        if len(chosen) == NL:
            base = [0] * len(tgt); enz = []
            for jj in chosen:
                k, _, own = allc[jj]
                if k[0] == "S": base[own[0]] += 1
                else: enz.append(own)
            for pick in itertools.product(*enz):
                if len(set(pick)) < len(pick): continue
                c = base[:]
                for i in pick: c[i] += 1
                if all(x <= y for x, y in zip(c, cap)): comps.add(tuple(c))
            return
        if len(allc) - j < NL - len(chosen): return
        s2 = add(st, allc[j][1])
        if s2 is not None: chosen.append(j); dfs(j + 1, s2, chosen); chosen.pop()
        dfs(j + 1, st, chosen)
    dfs(0, (list(range(NL)), [0] * NL, [False] * NL), [])
    t1 = tuple([1] * len(tgt))
    if t1 not in comps: return "target not a basis"
    comps.discard(t1)
    gaps = [sum(dv[i] * (c[i] - 1) for i in range(len(tgt))) for c in comps]
    return f"ok, {len(comps)} competitors, min gap {min(gaps) if gaps else None}"
