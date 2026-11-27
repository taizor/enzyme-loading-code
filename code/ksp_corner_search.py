"""Local search for a realizable corner at which a target's vertex value equals a form Q: start from a guessed corner,
change the options of up to D tiers (exhaustive over pairs/triples of tiers), exact check of candidates that agree
numerically.  Usage: KS_PH=.. ksp_corner_search.py T "i;base;k;f" "start corner dict" "Q" [D]"""
import sys, re, ast, itertools, random, numpy as np, sympy as sp
T = int(sys.argv[1]); spec, start, Qs = sys.argv[2], ast.literal_eval(sys.argv[3]), sys.argv[4]; D = int(sys.argv[5]) if len(sys.argv) > 5 else 2
sys.argv = [sys.argv[0], str(T), "1", "1"]
import ksp_family as F, kshare_univ as U
i, base, k, f = spec.split(";"); base = tuple(base.split(",")); k = int(k); f = int(f)
mono = tuple(sorted([F.species(base[t], t) for t in range(T)] + [F.species("C1", k), F.species("FC", f)], key=str))
c = str(U.symbolic(F.Sx, mono, U.Rows(F.Sx)))
syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)) - {"W"}) + ["W"]; nS = len(syms) - 1
dd = F.parse_poly(c, syms); E = np.array(list(dd.keys())); C = np.array([float(v) for v in dd.values()])
heads = {}
for kk, s_ in enumerate(syms[:-1]):
    head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = kk
byt = {}
for h in heads: byt.setdefault(F.tier_of(h), []).append(h)
tiers = sorted(byt); opts = {t: F.tier_options(t, byt[t]) for t in tiers}
tier_sym = np.array([F.tier_of(s_.rsplit("_", 1)[0]) for s_ in syms[:-1]])
NS = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W"); loc = {f"n{t}": NS[t] for t in range(T)}; loc["W"] = WS
Qe = sp.sympify(Qs, locals=loc); Qf = sp.lambdify(list(NS) + [WS], Qe)
random.seed(1); pts = [([random.randint(2, 9) for _ in range(T)], random.randint(3, 50)) for _ in range(3)]
def value_at(ch, n, w):
    nz = np.zeros(nS, bool)
    for t in tiers:
        for h, pt in zip(byt[t], ch[t]):
            for j, kk in heads[h].items(): nz[kk] = bool(pt[j])
    act = ~((E[:, :nS] > 0) & ~nz[None, :]).any(axis=1)
    nv = np.array([n[t] for t in tier_sym], float)
    return float((C[act] * np.prod(nv[None, :] ** E[act][:, :nS], axis=1) * w ** E[act][:, nS]).sum())
def ok(ch): return all(abs(value_at(ch, n, w) - Qf(*n, w)) < 1e-6 * max(1, abs(Qf(*n, w))) for n, w in pts)
st = {t: tuple(start[h] for h in byt[t]) for t in tiers}
for t in tiers: assert st[t] in opts[t], (t, st[t], opts[t])
tried = 0
for d in range(0, D + 1):
    for ts in itertools.combinations(tiers, d):
        for choice in itertools.product(*[opts[t] for t in ts]):
            ch = dict(st); ch.update(dict(zip(ts, choice))); tried += 1
            if ok(ch):
                print(f"FOUND after {tried} corners, changed tiers {ts}:", {h: p for t in tiers for h, p in zip(byt[t], ch[t])}); sys.exit(0)
print(f"none within distance {D} ({tried} corners)")
