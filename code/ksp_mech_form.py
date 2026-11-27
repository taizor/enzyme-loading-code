"""Symbolic form of a discovered mechanism: formula i; enumerate realizable combos (as ksp_mech_discover), pick the one
with the largest root at the given size (flint, exact substitution), print its vertex value factored.
Usage: ksp_mech_form.py formulas.pkl "i:n,n,..;i:n,n,.." """
import sys, re, pickle, itertools, numpy as np, flint, sympy as sp
path = sys.argv[1]; d = pickle.load(open(path, "rb")); T, m = d["T"], d["m"]
def kind_of(head): return "k" if head[0] == "k" else head.split("_")[0][:-1]
def tier_of(head): return int(head[1:]) if head[0] == "k" else int(head.split("_")[0][-1])
def corners(t): return [(0,), (1,)] if m[t] == 1 else [(0, 0), (1, 0), (0, 1)]
def tier_options(t, heads):
    cs = corners(t); out = set()
    for ch in itertools.product(cs, repeat=len(heads)):
        for st, en in itertools.permutations(range(len(cs)), 2):
            S, E = cs[st], cs[en]; used = set(); ok = True
            for h, c in zip(heads, ch):
                k = kind_of(h)
                if c == S: slot = (k, "start")
                elif c == E: slot = (k, "end")
                else: ok = False; break
                if k == "x" and slot[1] == "end" and t != T - 1: ok = False; break
                if k == "k" and slot[1] != "end": ok = False; break
                if slot in used: ok = False; break
                used.add(slot)
            if ok: out.add(ch); break
    return sorted(out)
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = ctx.gens()
NS = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W"); loc = {f"n{t}": NS[t] for t in range(T)}; loc["W"] = WS
for job in sys.argv[2].split(";"):
    i, s = job.split(":"); i = int(i); size = [int(x) for x in s.split(",")]
    mo, c = d["formulas"][i]
    syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)))
    heads = {}
    for s_ in syms:
        if s_ == "W": continue
        head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = s_
    byt = {}
    for h in heads: byt.setdefault(tier_of(h), []).append(h)
    tiers = sorted(byt); opts = [tier_options(t, byt[t]) for t in tiers]
    best = (-1e18, None)
    for ch in itertools.product(*opts):
        env = {"W": G[T]}
        for t, cht in zip(tiers, ch):
            for h, pt in zip(byt[t], cht):
                for j, s_ in heads[h].items(): env[s_] = G[t] if pt[j] else 0
        val = eval(c, {}, env)
        if not isinstance(val, flint.fmpz_mpoly): continue
        dd = val.to_dict(); deg = int(max(e[T] for e in dd))
        if deg == 0: continue
        co = [0.0] * (deg + 1)
        for e, cc in dd.items():
            x = float(int(cc))
            for t in range(T): x *= float(size[t]) ** int(e[t])
            co[deg - int(e[T])] += x
        if co[0] <= 0: continue
        rr = [z.real for z in np.roots(co) if abs(z.imag) < 1e-7 * max(1, abs(z))]
        if rr and max(rr) > best[0]: best = (max(rr), val)
    print(i, mo, " root", round(best[0], 6), flush=True)
    print("   ", sp.factor(sp.sympify(str(best[1]).replace("^", "**"), locals=loc)), flush=True)
