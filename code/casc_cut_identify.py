"""Identify the factors of non-chain universal formulas (T tiers) with irreducible factors of the universal formulas of
shorter cascades.  A factor living on tiers a..b is shifted to 0..L-1 (L = b-a+1) and compared, up to sign, with the
irreducible factors of all L-tier formulas.  Also records the tier range type (top: a = 0, bottom: b = T-1, inner).
Usage: casc_cut_identify.py T"""
import sys, re, pickle, flint
from collections import Counter, defaultdict
T = int(sys.argv[1])
def load(L):
    return pickle.load(open(f"casc_T{L}_{'P' * L}.pkl", "rb"))["formulas"]
def occ(m, TT): return tuple(sum(1 for v in m if v[0] != "u" and v[1] == t) for t in range(TT))
SYM = re.compile(r"\b([xpq])(\d+)_(\d+)\b|\bk(\d+)\b")
def tiers_of(s): return sorted({int(m.group(2)) if m.group(1) else int(m.group(4)) for m in SYM.finditer(s)})
def shift(s, a):
    def rep(m):
        if m.group(1): return f"{m.group(1)}{int(m.group(2)) - a}_{m.group(3)}"
        return f"k{int(m.group(4)) - a}"
    return SYM.sub(rep, s)
NAMES = ["W"] + [f"{c}{t}_{l}" for t in range(T) for c in "xpq" for l in range(1, 4)] + [f"k{t}" for t in range(T)]
ctx = flint.fmpz_mpoly_ctx.get(tuple(NAMES), "lex"); G = dict(zip(NAMES, ctx.gens()))
def P(s):
    p = eval(s.replace("^", "**"), {}, dict(G)); return p if isinstance(p, flint.fmpz_mpoly) else p + 0 * G["W"]
def irr(s):
    c, fac = P(s).factor(); return [f for f, e in fac]
def canon(f):
    s = str(f); t = str(-f); return min(s, t)
REF = {}
for L in range(1, T):
    S = set()
    for m, c in load(L):
        for f in irr(c): S.add(canon(f))
    REF[L] = S; print(f"L = {L}: {len(S)} irreducible factors", flush=True)
cnt = Counter(); miss = defaultdict(list)
for m, c in load(T):
    if all(o == 1 for o in occ(m, T)[1:T - 1]): continue
    for f in irr(c):
        s = str(f); ts = tiers_of(s)
        if not ts:
            cnt["W only"] += 1; continue
        a, b = ts[0], ts[-1]; L = b - a + 1; kind = "top" if a == 0 and b < T - 1 else ("bottom" if b == T - 1 and a > 0 else ("inner" if a > 0 else "FULL"))
        if L == T: cnt["FULL range"] += 1; miss["FULL"].append(s); continue
        g = P(shift(s, a)); ok = canon(g) in REF[L]
        cnt[(kind, L, ok)] += 1
        if not ok and len(miss[(kind, L)]) < 4: miss[(kind, L)].append(shift(s, a))
print(f"T = {T}:", dict(sorted(cnt.items(), key=str)))
for k, v in miss.items():
    for s in v[:3]: print("  NOT FOUND", k, s[:180])
