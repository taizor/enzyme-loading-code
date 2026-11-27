"""Kinase on the two ends: cross-tabulate 'tight ring' patterns (no u_K, no u_T, a_t = 2t + 2 left columns at every cut,
a_t counting species of tiers <= t and u_F of tiers <= t) against the presence of a loop factor (a factor touching tier 0
and tier L).  Usage: ks_tight_class.py ksu_T3_02.pkl"""
import sys, pickle, re, collections, flint
d = pickle.load(open(sys.argv[1], "rb")); T = d["T"]; L = T - 1; F = d["formulas"]
def tier(sym):
    m = re.match(r"([xfk])(\d+)_", sym)
    if m: return int(m.group(2))
    m = re.match(r"c(\d)(\d+)_", sym); return int(m.group(2))
allsyms = sorted({s for _, f in F for s in re.findall(r"[A-Za-z]\w*", f)})
ctx = flint.fmpz_mpoly_ctx.get(allsyms, "lex"); gens = dict(zip(allsyms, ctx.gens()))
def vtier(v):
    if v[0] == "u": return int(v[1][1:]) if v[1][0] in "FT" else None
    return v[1]
def cls(pat):
    if ("u", "K") in pat or any(v[0] == "u" and v[1][0] == "T" for v in pat): return "uK/uT"
    cnt = [sum(1 for v in pat if vtier(v) is not None and vtier(v) <= t) for t in range(L)]
    return "tight" if all(c == 2 * t + 2 for t, c in enumerate(cnt)) else "nontight"
tab = collections.Counter()
for pat, f in F:
    p = eval(f, {}, gens)
    if isinstance(p, int): p = ctx.from_dict({(0,) * len(allsyms): p})
    c, facs = p.factor(); loopf = 0
    for g, e in facs:
        degs = [max(m[i] for m in g.monoms()) for i in range(len(allsyms))]
        ts = {tier(s) for s, dg in zip(allsyms, degs) if dg > 0 and s != "W"}
        if 0 in ts and L in ts: loopf += 1
    tab[(cls(pat), loopf)] += 1
for k in sorted(tab): print(k, tab[k])
