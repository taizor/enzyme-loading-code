"""Unsafe side of decoupled placements by the Newton test (casc_newton.unsafe_at): for each critical core, at a size where it
is the unique maximum, try rung-vertex combinations built from the sub-path mechanisms (span tiers) and the lone-cycle
options (other tiers); report a combination with a negative-coefficient Newton vertex just below W* (wrong-sign states exist
at loading slightly above 1/W*), and whether one exists just above.
Usage: casc_decoupled_newton.py phos formulas.pkl scan.pkl "span kinds options" [max combos per core]
 span kinds options: semicolon-separated tier->kind lists, e.g. "0:f,r;1:f0,r0" ; tiers not listed get the lone options."""
import sys, itertools, math, numpy as np, sympy as sp, pickle
import casc_newton as CN
from casc_hull import load
_L = {}; _PRE = {}
def _prep(path):
    d, T_, F, sig = load(path); pre = []
    for mono, c in F:
        labs = sorted({v for v in mono if v[0] != "u"}, key=str)
        syms = sorted([x for x in c.free_symbols if x != CN.W], key=str)
        info = []
        for s_ in syms:
            st = str(s_)
            if st[0] == "k": info.append(("kap", int(st[1:]), None)); continue
            kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; tt, lab = st[1:].split("_"); info.append((kind, int(tt), int(lab)))
        pre.append((mono, labs, info, sp.lambdify([CN.W] + syms, c, "math")))
    return T_, pre
def support_fast(path, ns, combo, Wv):
    if path not in _PRE: _PRE[path] = _prep(path)
    T_, pre = _PRE[path]; P = CN.positions(ns, combo); sup = {}
    R = {}
    for t_, nn_ in enumerate(ns):
        R[("X", t_)] = range(nn_ + 1) if t_ == T_ - 1 else range(nn_); R[("KX", t_)] = range(nn_); R[("PX", t_)] = range(nn_)
    for mono, labs, info, f in pre:
        for idx in itertools.product(*[R[(v[0], v[1])] for v in labs]):
            asg = dict(zip(labs, idx))
            if len({(v[0], v[1], i) for v, i in asg.items()}) < len(labs): continue
            vals = [P[("kap", tt)] if kind == "kap" else P[(kind, tt, asg[(kind, tt, lab)])] for kind, tt, lab in info]
            v = f(Wv, *vals)
            if abs(v) < 1e-12: continue
            key = tuple(sorted(((x[0], x[1], asg[x]) if x[0] != "u" else x) for x in mono))
            sup[key] = v
    return sup
def unsafe_at(path, ns, combo, Wv):
    sup = support_fast(path, ns, combo, Wv)
    neg = sorted([(v, mo) for mo, v in sup.items() if v < 0])
    for v, mo in neg[:40]:
        delta, w = CN.newton(sup, mo)
        if delta > 1e-7: return len(sup), len(neg), (mo, v, delta, w)
    return len(sup), len(neg), None
PH = sys.argv[1].split(","); FP = sys.argv[2]; SP = sys.argv[3]; SPEC = sys.argv[4]; CAP = int(sys.argv[5]) if len(sys.argv) > 5 else 64
T = len(PH); n = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{i}": n[i] for i in range(T)}; loc["W"] = W
VS = {"f": (1, 0, -1), "f0": (1, 0, 0), "f1": (1, 1, -1), "r": (-1, -1, -2), "b": (-1, 0, -2), "rb": (-1, 0, -1), "r0": "r0"}
LONE = ["f", "f0", "f1", "rb", "b"]
opts = {t: LONE for t in range(T)}
for part in SPEC.split(";"):
    if part.strip():
        t, ks = part.split(":"); opts[int(t)] = ks.split(",")
crit = pickle.load(open(SP, "rb"))["crit"]
from casc_assign_unsafe_core import cores
def core_of(g):
    _, fl = sp.factor_list(sp.expand(g)); c = 1
    for f, e in fl:
        if not f.has(W): continue
        cs = sp.Poly(f, W).all_coeffs()
        if cs[0].could_extract_minus_sign(): cs = [-x for x in cs]; f = -f
        if all(all(y > 0 for y in sp.Poly(sp.expand(x), *n).coeffs()) for x in cs if x != 0): continue
        c *= f
    return sp.expand(c)
groups = {}
for k, pts in crit.items(): groups.setdefault(core_of(sp.sympify(k, locals=loc)), []).extend(pts)
for cg, pts in groups.items():
    ns = sorted(pts, key=lambda s: (sum(s), s))[0]
    gs = sp.Poly(cg.subs(dict(zip(n, ns))), W); Wst = max(float(sp.re(r)) for r in gs.nroots() if abs(sp.im(r)) < 1e-12)
    found = None; tried = 0
    for combo_k in itertools.product(*[opts[t] for t in range(T)]):
        tried += 1
        if tried > CAP: break
        cb = []
        for t in range(T):
            k = combo_k[t]
            if k == "r0": cb += [(-1, 0, -2)] + [(-1, -1, -2)] * (ns[t] - 1)
            else: cb += [VS[k]] * ns[t]
        _, _, best = unsafe_at(FP, list(ns), cb, Wst * (1 - 1e-4))
        if best:
            _, _, best2 = unsafe_at(FP, list(ns), cb, Wst * (1 + 1e-4))
            found = (combo_k, best[2], best2 is not None); break
    print(f"core {str(sp.factor(cg))[:90]} at {ns}, W* = {Wst:.5g}: " + (f"Newton vertex below with {found[0]} (margin {found[1]:.3f}); above as well: {found[2]}" if found else f"none in {tried - 1} combos"), flush=True)
