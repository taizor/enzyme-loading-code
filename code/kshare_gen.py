"""Generate only MATCHABLE patterns for kinase sharing (T tiers, placement S): a nonzero Cauchy-Binet term needs a perfect
matching of the D variables to the D conservation laws (a variable's column law support lies in its own law support).
Every law picks an item (u, X, complex) whose support contains it; count vectors are deduplicated law by law; caps:
u and X at most 1, complexes at most |support| (= 2).  Each count vector is expanded into labelled patterns as in
kshare_univ.patterns (complex count 2: labels (1,2) or the squared label 1).  This is exactly the subset of
kshare_univ.patterns that passes kshare_univ.matchable, generated without the raw enumeration.
Usage (library): gen(Sx) -> iterator of patterns;  kshare_gen.py T "S" : counts (and, for T <= 4, a comparison with
the raw generator + matchable filter)."""
import sys, itertools, time
import kshare_univ as U
def gen(Sx, verbose=False):
    D = Sx["D"]; its = U.items(Sx)
    lab = [it + ((1,) if it[0] in ("X", "C", "FC") else ()) for it in its]
    supp = [frozenset(j for j, x in enumerate(U.law(Sx, v)) if x) for v in lab]
    cap = [1 if it[0] in ("u", "X") else len(supp[k]) for k, it in enumerate(its)]
    by_law = [[k for k in range(len(its)) if j in supp[k]] for j in range(D)]
    states = {tuple([0] * len(its))}; t0 = time.time()
    for j in range(D):
        nxt = set()
        for st in states:
            for k in by_law[j]:
                if st[k] < cap[k]:
                    l = list(st); l[k] += 1; nxt.add(tuple(l))
        states = nxt
        if verbose: print(f"   law {j + 1}/{D}: {len(states)} count vectors ({time.time() - t0:.0f}s)", flush=True)
    for st in states:
        per = []
        for k, n in enumerate(st):
            if n == 0: continue
            it = its[k]
            if it[0] == "u": per.append([[it]]); continue
            if it[0] == "X": per.append([[("X", it[1], 1)]]); continue
            opts = [[it + (1,), it + (2,)]] if n == 2 else []
            opts = ([[it + (lb,) for lb in range(1, n + 1)]] + ([[it + (1,)] * 2] if n == 2 else []))
            per.append(opts)
        for ch in itertools.product(*per): yield tuple(v for part in ch for v in part)
if __name__ == "__main__":
    T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}; Sx = U.setup(T, S)
    t0 = time.time(); G = set(tuple(sorted(p, key=str)) for p in gen(Sx, verbose=True))
    print(f"T = {T}, S = {sorted(S)}: {len(G)} matchable patterns ({time.time() - t0:.0f}s)", flush=True)
    if T <= 4 and len(sys.argv) > 3:
        R = set(tuple(sorted(p, key=str)) for p in U.patterns(Sx) if U.matchable(Sx, p))
        print(f"   raw generator + matchable filter: {len(R)}; identical: {R == G}")
