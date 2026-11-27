"""Probe target monomials over ALL realizable hull corners (kinase sharing, T tiers, placement S).
For each target tier i and family (odd / even, kshare_probe.target) the coefficient is computed symbolically once, then
evaluated at every realizable corner assignment (rule of kshare_unsafe.py: per tier a straight path between two distinct
corners; free forms at the start, or also at the end on the last tier; kappa at the end; one variable per type per
corner).  A vertex value counts if it equals q(W) (W - K(n)) with q a nonzero polynomial in W alone with nonnegative
coefficients.  Prints, per tier and family, the forms K that are largest at some sample size.
Usage: kshare_probe2.py T "S" [i ...]"""
import sys, itertools, random, sympy as sp, symengine as se, flint
import kshare_univ as U
from kshare_probe import target
T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}
tiers = [int(x) for x in sys.argv[3:]] if len(sys.argv) > 3 else list(range(T))
Sx = U.setup(T, S); m = Sx["m"]
CTX = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = CTX.gens()
ENV = {f"n{t}": G[t] for t in range(T)}; ENV["W"] = G[T]
nS = [se.Symbol(f"n{t}") for t in range(T)]
def corners(t): return [(0,), (nS[t],)] if m[t] == 1 else [(0, 0), (nS[t], 0), (0, nS[t])]
def kind_of(head): return "k" if head[0] == "k" else head.split("_")[0][:-1]
def realizable(assign):
    by_t = {}
    for (h, t), c in assign: by_t.setdefault(t, []).append((kind_of(h), c))
    for t, lst in by_t.items():
        cs = corners(t); ok_t = False
        for st, en in itertools.permutations(range(len(cs)), 2):
            S_, E_ = cs[st], cs[en]; used = set(); ok = True
            for k, c in lst:
                if c == S_: slot = (k, "start")
                elif c == E_: slot = (k, "end")
                else: ok = False; break
                if k == "x" and slot[1] == "end" and t != T - 1: ok = False; break
                if k == "k" and slot[1] != "end": ok = False; break
                if slot in used: ok = False; break
                used.add(slot)
            if ok: ok_t = True; break
        if not ok_t: return False
    return True
def groups(e):
    g = {}
    for s in e.free_symbols:
        st = str(s)
        if st == "W": continue
        head, j = st.rsplit("_", 1)
        t = int(head[1:].split("_")[0]) if st[0] == "k" else int(head.split("_")[0][-1])
        g.setdefault((head, t), {})[int(j)] = s
    return sorted(g.items(), key=lambda kv: str(kv[0]))
def form_of(v):
    """v = q(W) (W - K(n)) with q in N[W] \\ 0 -> K as flint poly (in n), else None."""
    P = eval(v.replace("^", "**"), {}, dict(ENV))
    if not isinstance(P, flint.fmpz_mpoly) or P == 0: return None
    c, facs = P.factor(); lin = None; rest = c + 0 * G[0]
    for f, e in facs:
        dn = f.degrees()[:T]
        if any(dn):
            if lin is not None or e != 1 or f.degrees()[T] != 1: return None
            lin = f
        else: rest = rest * f ** e
    if lin is None: return None
    d = lin.to_dict(); a = [cf for ex, cf in d.items() if ex[T] == 1]
    if len(a) != 1 or any(ex[T] == 1 and any(ex[:T]) for ex in d): return None
    a = int(a[0]); rest = rest * a
    if any(cf < 0 for cf in rest.coeffs()): return None
    K = -(lin - a * G[T])
    if a != 1:
        q, r = divmod(K, a + 0 * G[0])
        if r != 0: return None
        K = q
    return K
random.seed(5)
SAMPLES = [tuple(random.randint(1, 9) for _ in range(T)) for _ in range(40)] + [tuple([1] * T)]
def val(K, n): return int(K(*(list(n) + [0])))
for i in tiers:
    for fam in ("odd", "even"):
        mono, _ = target(T, S, Sx, i, fam)
        if len(mono) != Sx["D"]: continue
        e = U.symbolic(Sx, mono, U.Rows(Sx))
        if e == 0: print(f"tier {i} {fam}: coefficient 0"); continue
        g = groups(e); found = {}
        for ch in itertools.product(*[corners(t) for (h, t), _ in g]):
            assign = [(key, c) for (key, _), c in zip(g, ch)]
            if not realizable(assign): continue
            sub = {}
            for ((h, t), syms), pt in zip(g, ch):
                for j, s in syms.items(): sub[s] = pt[j]
            v = str(se.expand(e.subs(sub)))
            K = form_of(v)
            if K is not None: found[str(K)] = (K, dict(assign))
        best = set()
        for n in SAMPLES:
            if not found: break
            mx = max(val(K, n) for K, _ in found.values())
            best |= {k for k, (K, _) in found.items() if val(K, n) == mx}
        print(f"tier {i} {fam}: {len(found)} certified forms; maximal: " + "; ".join(str(sp.factor(sp.sympify(k.replace('^', '**')))) for k in sorted(best)), flush=True)
