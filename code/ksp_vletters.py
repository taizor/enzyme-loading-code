"""Vertex letters of the 20-state transfer (K and P on every tier): for every tier type (first, mid, last), every multiset of
tier variables (kinds X, C0, C1, FC, u*, labels; a variable listed twice = complex + carrier) with a nonzero letter, and every
vertex of the box used by kshare_vertex.py (each variable's position and kappa independently at a corner: 0 or n on tier 0,
(0,0), (n,0), (0,n) on two-route tiers), the 20 x 20 letter as polynomials in (n, W).  Deduplicated.
Output: ksp_vletters.pkl = {typ: [letter dict (si, so) -> sympy expr, ...]}, with provenance.
Usage: ksp_vletters.py [maxsize]"""
import sys, itertools, collections, pickle, time
import sympy as sp
import ksp_tletters as TL
W, n = sp.symbols("W n")
KINDS = {"first": ["X", "C0", "FC", "uK", "uP", "uT"], "mid": ["X", "C0", "C1", "FC", "uT"], "last": ["X", "C0", "C1", "FC"]}
UNIQ = {"X", "uK", "uP", "uT"}
def multisets(typ, size):
    """lists of (kind, label); a complex kind with count c gets labels: all distinct, or the first one doubled."""
    for ms in itertools.combinations_with_replacement(KINDS[typ], size):
        cnt = collections.Counter(ms); parts = []; ok = True
        for k, c in sorted(cnt.items()):
            if k in UNIQ and c > 1: ok = False; break
            opts = [[(k, l) for l in range(1, c + 1)]]
            if c >= 2: opts.append([(k, 1), (k, 1)] + [(k, l) for l in range(2, c)])
            parts.append(opts)
        if not ok: continue
        for ch in itertools.product(*parts):
            vb = [v for part in ch for v in part]
            if all(x <= 2 for x in collections.Counter(vb).values()): yield vb
def sym_letter(typ, vb):
    m = 1 if typ == "first" else 2; heads = sorted(set(vb)); pos = {}
    for h in heads:
        if h[0].startswith("u"): continue
        pos[h] = tuple(sp.Symbol(f"y{j}_{h[0]}{h[1]}") for j in range(m))
    kap = None if typ == "last" else tuple(sp.Symbol(f"k{j}") for j in range(m))
    opts = [TL.vecs(typ, h[0], pos.get(h), kap, W) for h in vb]
    M = TL.letter(typ, opts, W, keys=[str(h) for h in vb])
    return {k: sp.expand(v) for k, v in M.items() if sp.expand(v) != 0}, pos, kap
def corners(typ):
    return [(0,), (1,)] if typ == "first" else [(0, 0), (1, 0), (0, 1)]
def vertex_letters(typ, vb, M, pos, kap):
    groups = [g for g in pos.values()] + ([kap] if kap is not None else [])
    used = set().union(*[e.free_symbols for e in M.values()]) - {W}
    groups = [g for g in groups if any(s in used for s in g)]
    for ch in itertools.product(corners(typ), repeat=len(groups)):
        sub = {s: c * n for g, cc in zip(groups, ch) for s, c in zip(g, cc)}
        L = {k: sp.expand(v.subs(sub)) for k, v in M.items()}
        L = {k: v for k, v in L.items() if v != 0}
        if L: yield ch, L
def key(L): return tuple(sorted((k, str(v)) for k, v in L.items()))
if __name__ == "__main__":
    maxsize = int(sys.argv[1]) if len(sys.argv) > 1 else 4; out = {}; t0 = time.time()
    for typ in ("first", "mid", "last"):
        seen = {}; nms = 0
        for size in range(0, maxsize + 1):
            for vb in multisets(typ, size):
                M, pos, kap = sym_letter(typ, vb)
                if not M: continue
                nms += 1
                for ch, L in vertex_letters(typ, vb, M, pos, kap):
                    kk = key(L)
                    if kk not in seen: seen[kk] = (L, (tuple(vb), ch))
        out[typ] = list(seen.values())
        print(f"{typ}: {nms} multisets with a nonzero letter, {len(seen)} distinct vertex letters ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(out, open("ksp_vletters.pkl", "wb"))
