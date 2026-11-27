"""Fast version of depth_weights.py: law feasibility by the graph rule (columns = edges e_a + e_b or half-edges e_a;
a set of n columns is a basis iff every connected component has exactly one unbalanced element: a half-edge or an odd
cycle -- here every edge is a 'sum' edge, so a cycle is unbalanced iff it is odd).  Distinct columns required (shared
enzyme columns: P for all PX, E1 for u_E1 and KX_0).
Usage: depth_weights_fast.py T [check]   (check: compare with the determinant test on every candidate)"""
import sys, itertools, collections, pickle
T = int(sys.argv[1]); CHECK = len(sys.argv) > 2
MECH = pickle.load(open(f"mech_transfer_T{T}.pkl", "rb"))
D = T + 2
NODES = ["e0", "e1"] + [f"F{t}" for t in range(T)]; IDX = {v: i for i, v in enumerate(NODES)}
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
def is_basis(cols):
    n = len(NODES)
    if len(cols) != n: return False
    par = list(range(n)); parity = [0] * n; unbal = [False] * n
    def find(a):
        if par[a] == a: return a, 0
        r, p = find(par[a]); par[a] = r; parity[a] ^= p; return r, parity[a]
    for c in cols:
        if len(c) == 1:
            r, _ = find(IDX[c[0]])
            if unbal[r]: return False
            unbal[r] = True
        else:
            a, b = IDX[c[0]], IDX[c[1]]
            ra, pa = find(a); rb, pb = find(b)
            if ra == rb:
                if pa == pb + 1 - 1 and (pa ^ pb) == 0:   # edge closes a cycle; sum edges: cycle odd iff pa == pb
                    if unbal[ra]: return False
                    unbal[ra] = True
                else: return False                         # even cycle: dependent
            else:
                if unbal[ra] and unbal[rb]: return False
                par[ra] = rb; parity[ra] = pa ^ pb ^ 1; unbal[rb] = unbal[ra] or unbal[rb]
    return all(unbal[find(i)[0]] for i in range(n))
def law_feasible(mono):
    opts = []
    for v in mono:
        o = []
        if v[0] != "u": o.append((("S",) + v, species(v)))
        e = enzyme(v)
        if e: o.append((("E", e[0]), e[1]))
        opts.append(o)
    for ch in itertools.product(*opts):
        keys = [k for k, _ in ch]
        if len(set(keys)) < len(keys): continue
        if is_basis([c for _, c in ch]): return True
    return False
def depths(tgt):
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
    assert len(dv) == len(tgt) and len(dist) == len(NODES), ("target species columns are not a rooted spanning forest", tgt)
    return dv
if CHECK:
    sys.argv = sys.argv[:2]
    import unsafe_superset as U
    from casc_univ import law_feasible as lf_det
    def conv(v): return ("u", "E1") if v[0] == "u" else (v[0], v[1], 1)
bad_total = 0; mism = 0
for word, M in MECH.items():
    tgt = [("u", None) if k == "u" else (k, 0) for k, l in M["E0"]] + [(k, t) for t, k in enumerate(M["mids"], 1)] + [(k, T - 1) for k, l in M["EL"]]
    assert is_basis([species(v) for v in tgt])
    dv = depths(tgt); caps = [1 if v[0] in ("u", "X") else 2 for v in tgt]; nc = 0; bad = 0; worst = None
    for c in itertools.product(*[range(k + 1) for k in caps]):
        if sum(c) != D or all(x == 1 for x in c): continue
        mono = tuple(v for v, k in zip(tgt, c) for _ in range(k))
        ok = law_feasible(mono)
        if CHECK and ok != lf_det(U.S, tuple(conv(v) for v in mono)): mism += 1
        if not ok: continue
        nc += 1; gap = sum(dv[v] * (k - 1) for v, k in zip(tgt, c))   # sum depth(squared) - sum depth(omitted)
        worst = gap if worst is None else min(worst, gap)
        if gap <= 0: bad += 1
    bad_total += bad
    print(f"{word:26s} competitors {nc:5d}  min gap {worst}  bad {bad}", flush=True)
print("TOTAL BAD", bad_total, "| det-test mismatches", mism if CHECK else "n/a")
