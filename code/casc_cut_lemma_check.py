"""Check of the cut lemma: if c_t(m) = t + 3 (casc_cut_count.py), the formula of m factors into a part in the variables of
tiers <= t (x, p, q of tiers <= t and kappa_0..kappa_t) and a part in the variables of tiers > t (W may sit in both).
Usage: casc_cut_lemma_check.py T [formulas.pkl]"""
import sys, re, pickle, flint
from collections import Counter
T = int(sys.argv[1]); F = pickle.load(open(sys.argv[2] if len(sys.argv) > 2 else f"casc_T{T}_{'P' * T}.pkl", "rb"))["formulas"]
def lvl(E): return -1 if E in ("E1", "P") else int(E[1:]) - 1
def cvec(m): return [sum(1 for v in m if v[0] != "u" and v[1] <= t) + sum(1 for v in m if v[0] == "u" and lvl(v[1]) <= t) for t in range(T - 1)]
names = sorted({s for _, c in F for s in re.findall(r"[a-zA-Z_][a-zA-Z0-9_]*", c)})
ctx = flint.fmpz_mpoly_ctx.get(tuple(names), "lex"); G = dict(zip(names, ctx.gens()))
def tier(s): return None if s == "W" else (int(s[1:]) if s[0] == "k" else int(s[1:].split("_")[0]))
cnt = Counter()
for m, c in F:
    cv = cvec(m); ts = [t for t in range(T - 1) if cv[t] == t + 3]
    if not ts: continue
    p = eval(c, {}, dict(G))
    if not isinstance(p, flint.fmpz_mpoly): cnt["constant"] += 1; continue
    _, fac = p.factor(); ok = True
    for t in ts:
        for f, e in fac:
            dg = f.degrees(); tt = {tier(names[i]) for i in range(len(names)) if dg[i] > 0} - {None}
            if tt and min(tt) <= t < max(tt): ok = False
    cnt["separated" if ok else "VIOLATION"] += 1
print(f"T = {T}:", dict(cnt))
