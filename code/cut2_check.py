"""Generalised cut lemma (interface lemma), check against all universal formulas.
For a monomial m and a cut t (0 <= t <= T-2) let
   N_t = #(non-enzyme species of tiers <= t) + [u_E1] + #(u_{K_s}, 1 <= s <= t),   I_t = [u_P] + [u_{K_{t+1}}].
Claim: if {N_t, ..., N_t + I_t} meets {t+1, t+3}, the formula factors at t (every irreducible factor lives on tiers <= t
or on tiers > t, W allowed in both).  Corollary: a formula with no such cut is a TIGHT CHAIN monomial (tier 0 + u_E1 = 2,
one species in every middle tier, two species in the last tier, no u_P and no internal u_K).
Usage: cut2_check.py T formulas.pkl"""
import sys, re, pickle, flint
from collections import Counter
T = int(sys.argv[1]); F = pickle.load(open(sys.argv[2], "rb"))["formulas"]
def N(m, t):
    return (sum(1 for v in m if v[0] != "u" and v[1] <= t) + sum(1 for v in m if v == ("u", "E1"))
            + sum(1 for v in m if v[0] == "u" and v[1][0] == "K" and int(v[1][1:]) <= t))
def I(m, t): return int(("u", "P") in m) + int(("u", f"K{t + 1}") in m)
def pred_cuts(m): return [t for t in range(T - 1) if {N(m, t) + i for i in range(I(m, t) + 1)} & {t + 1, t + 3}]
def occ(m): return tuple(sum(1 for v in m if v[0] != "u" and v[1] == t) for t in range(T))
def tight(m):
    o = occ(m)
    return (all(o[t] == 1 for t in range(1, T - 1)) and o[0] + int(("u", "E1") in m) == 2 and o[T - 1] == 2
            and ("u", "P") not in m and not any(v[0] == "u" and v[1][0] == "K" for v in m))
names = sorted({s for _, c in F for s in re.findall(r"[a-zA-Z_][a-zA-Z0-9_]*", c)})
ctx = flint.fmpz_mpoly_ctx.get(tuple(names), "lex"); G = dict(zip(names, ctx.gens()))
def tier(s): return None if s == "W" else (int(s[1:]) if s[0] == "k" else int(s[1:].split("_")[0]))
cnt = Counter(); bad = []
for m, c in F:
    pc = pred_cuts(m)
    p = eval(c, {}, dict(G))
    if not isinstance(p, flint.fmpz_mpoly): cnt["constant"] += 1; continue
    _, fac = p.factor()
    tsets = []
    for f, e in fac:
        dg = f.degrees(); tsets.append({tier(names[i]) for i in range(len(names)) if dg[i] > 0} - {None})
    sep = [t for t in range(T - 1) if all(not ts or max(ts) <= t or min(ts) > t for ts in tsets)]
    for t in pc:
        if t not in sep: bad.append((m, t))
    cnt[("predicted" if pc else "no-cut") + "/" + ("separates" if sep else "joint") + ("/tight" if tight(m) else "")] += 1
print(f"T = {T}: {len(F)} formulas: {dict(cnt)}")
print(f"   violations of the claim (predicted cut that does not separate): {len(bad)}", bad[:3])
