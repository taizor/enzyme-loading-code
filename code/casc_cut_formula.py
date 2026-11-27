"""Cut test at the FORMULA level: for each universal formula of a non-chain monomial, factor it (flint) and record, for
every factor, the set of tiers its position symbols / W belong to.  Classifies: 'split' (>= 2 factors with W, living on
different tier ranges), 'oneW' (one W-factor on a proper range, rest W-free), 'joint' (a W-factor touching tiers 0 and T-1).
Usage: casc_cut_formula.py T formulas.pkl"""
import sys, re, pickle, flint
from collections import Counter, defaultdict
T = int(sys.argv[1]); d = pickle.load(open(sys.argv[2], "rb")); F = d["formulas"]
def occ(m): return tuple(sum(1 for v in m if v[0] != "u" and v[1] == t) for t in range(T))
chain = lambda o: all(o[t] == 1 for t in range(1, T - 1))
names = sorted({s for _, c in F for s in re.findall(r"[a-zA-Z_][a-zA-Z0-9_]*", c)})
ctx = flint.fmpz_mpoly_ctx.get(tuple(names), "lex"); G = dict(zip(names, ctx.gens()))
def tier(s):
    if s == "W": return None
    return int(s[1:]) if s[0] == "k" else int(s[1:].split("_")[0])
res = Counter(); ex = defaultdict(list)
for m, c in F:
    o = occ(m)
    if chain(o): continue
    p = eval(c, {}, dict(G))
    if not isinstance(p, flint.fmpz_mpoly): res["constant"] += 1; continue
    _, fac = p.factor()
    wf = []
    for f, e in fac:
        dg = f.degrees(); vs = [names[i] for i in range(len(names)) if dg[i] > 0]
        if "W" in vs or True:
            ts = sorted({tier(v) for v in vs if v != "W"}); wf.append(("W" in vs, tuple(ts)))
    hasW = [ts for w, ts in wf if w]
    allts = sorted({t for _, ts in wf for t in ts})
    joint = any(ts and ts[0] == 0 and ts[-1] == T - 1 for w, ts in wf)
    key = "joint" if joint else ("split" if len(wf) >= 2 else "single-proper")
    res[key] += 1
    if len(ex[key]) < 3: ex[key].append((o, wf))
print(f"T = {T}: non-chain formulas {sum(res.values())}: {dict(res)}")
for k, v in ex.items():
    for o, wf in v: print(f"  {k}: occ {o}  factors (hasW, tiers) {wf}")
