"""Unsafe side for every T: weights w(v) = -depth of v's column in the rooted forest of the all-species basis B* of the
target (law vectors: X_t = F_t, KX_t = F_t + F_{t-1} (F_0 + e0), PX_t = F_t + e1, u_E1 = e0; roots = half-edges X_p and
u_E1).  Check: every law-feasible restricted competitor c (target variables only) has w.(c - t) < 0.
Usage: depth_weights.py T"""
import sys, itertools, collections
T = int(sys.argv[1]); sys.argv = sys.argv[:2]
import unsafe_superset as U
from casc_univ import law_feasible
D = U.D
def node_ends(v):
    k, t = v[0], v[1]
    if k == "u": return ("e0",)
    if k == "X": return (f"F{t}",)
    if k == "KX": return (f"F{t}", "e0" if t == 0 else f"F{t-1}")
    return (f"F{t}", "e1")
def depths(tgt):
    half = [v for v in tgt if len(node_ends(v)) == 1]
    edges = [v for v in tgt if len(node_ends(v)) == 2]
    dist = {}; dv = {}
    from collections import deque
    q = deque()
    for h in half: dist[node_ends(h)[0]] = 0; dv[h] = 0; q.append(node_ends(h)[0])
    while q:
        u = q.popleft()
        for e in edges:
            a, b = node_ends(e)
            if e in dv: continue
            if a == u and b not in dist: dist[b] = dist[u] + 1; dv[e] = dist[b]; q.append(b)
            elif b == u and a not in dist: dist[a] = dist[u] + 1; dv[e] = dist[a]; q.append(a)
    assert len(dv) == len(tgt), ("not a rooted forest", tgt, dv)
    return dv
bad_total = 0
for word, M in U.MECH.items():
    tgt = U.tgt_of(M); dv = depths(tgt); w = [-dv[v] for v in tgt]
    caps = [1 if (v[0] in ("u", "X")) else 2 for v in tgt]; nc = 0; bad = 0
    for c in itertools.product(*[range(k + 1) for k in caps]):
        if sum(c) != D or all(x == 1 for x in c): continue
        cnt = collections.Counter()
        for v, k in zip(tgt, c):
            if k: cnt[("u", v[1]) if v[0] == "u" else (v[0], v[1])] += k
        if not U.hall_ok(cnt): continue
        mono = tuple(v for v, k in zip(tgt, c) for _ in range(k))
        if not law_feasible(U.S, mono): continue
        nc += 1
        if sum(wi * (ci - 1) for wi, ci in zip(w, c)) >= 0: bad += 1
    bad_total += bad
    print(f"{word:22s} depths {[dv[v] for v in tgt]}  law-feasible competitors {nc}, not strictly below: {bad}", flush=True)
print("TOTAL BAD", bad_total)
