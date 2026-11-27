"""Vertex value of a target at ONE given corner, compared with a form Q.  Corner given as a python dict head -> tuple.
Usage: KS_PH=.. ksp_corner_eval.py T "i;base;k;f" "corner dict" "Q" """
import sys, re, ast, sympy as sp
T = int(sys.argv[1]); spec, corner, Qs = sys.argv[2], ast.literal_eval(sys.argv[3]), sys.argv[4]
sys.argv = [sys.argv[0], str(T), "1", "1"]
import ksp_family as F, kshare_univ as U, time
i, base, k, f = spec.split(";"); base = tuple(base.split(",")); k = int(k); f = int(f)
mono = tuple(sorted([F.species(base[t], t) for t in range(T)] + [F.species("C1", k), F.species("FC", f)], key=str))
t0 = time.time(); c = str(U.symbolic(F.Sx, mono, U.Rows(F.Sx))); print(f"symbolic {time.time()-t0:.1f}s, {len(c)} chars", flush=True)
syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)) - {"W"}) + ["W"]; nS = len(syms) - 1
dd = F.parse_poly(c, syms)
heads = {}
for kk, s_ in enumerate(syms[:-1]):
    head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = kk
assert set(heads) == set(corner), (sorted(heads), sorted(corner))
nz = [False] * nS
for h, pt in corner.items():
    for j, kk in heads[h].items(): nz[kk] = bool(pt[j])
tier_sym = [F.tier_of(s_.rsplit("_", 1)[0]) for s_ in syms[:-1]]
val = {}
for e, v in dd.items():
    if any(e[kk] > 0 and not nz[kk] for kk in range(nS)): continue
    agg = [0] * (T + 1)
    for kk in range(nS): agg[tier_sym[kk]] += e[kk]
    agg[T] = e[nS]; agg = tuple(agg); val[agg] = val.get(agg, 0) + v
val = {a: v for a, v in val.items() if v}
NS = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W"); loc = {f"n{t}": NS[t] for t in range(T)}; loc["W"] = WS
Q = sp.Poly(sp.sympify(Qs, locals=loc), *NS, WS); target = {tuple(m): int(v) for m, v in Q.terms()}
print("vertex value equals Q:", val == target)
if val != target:
    V = sum(v * WS**a[T] * sp.Mul(*[NS[t]**a[t] for t in range(T)]) for a, v in val.items())
    print("  value:", sp.factor(V)); print("  diff :", sp.factor(sp.expand(V - Q.as_expr())))
