import collections
def NODES_OF(T): return ["e0", "e1"] + [f"F{t}" for t in range(T)]
def species(v):
    k, t = v
    if k == "u": return ("e0",)
    if k == "X": return (f"F{t}",)
    if k == "KX": return (f"F{t}", "e0" if t == 0 else f"F{t-1}")
    return (f"F{t}", "e1")
def enzyme(v):
    k, t = v
    if k == "u": return ("E1", ("e0",))
    if k == "KX": return ("E1", ("e0",)) if t == 0 else (f"K{t}", (f"F{t-1}",))
    if k == "PX": return ("P", ("e1",))
    return None
def depths(tgt, T):
    NODES = NODES_OF(T)
    half = [v for v in tgt if len(species(v)) == 1]; edges = [v for v in tgt if len(species(v)) == 2]
    dist = {}; dv = {}; q = collections.deque()
    for h in half:
        nd = species(h)[0]; assert nd not in dist; dist[nd] = 0; dv[h] = 0; q.append(nd)
    while q:
        u = q.popleft()
        for e in edges:
            if e in dv: continue
            a, b = species(e)
            if a == u and b not in dist: dist[b] = dist[u] + 1; dv[e] = dist[b]; q.append(b)
            elif b == u and a not in dist: dist[a] = dist[u] + 1; dv[e] = dist[a]; q.append(a)
    assert len(dv) == len(tgt) and len(dist) == len(NODES), ("not a rooted spanning forest", tgt)
    return dv
