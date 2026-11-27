"""Helpers shared by casc_decoupled_sizefree.py: core of a critical value, and the support at a rung vertex with the
source (formula index, numeric index assignment) of every monomial."""
import itertools, sympy as sp
import casc_newton as CN
def core_of(g, n, W):
    _, fl = sp.factor_list(sp.expand(g)); c = 1
    for f, e in fl:
        if not f.has(W): continue
        cs = sp.Poly(f, W).all_coeffs()
        if cs[0].could_extract_minus_sign(): cs = [-x for x in cs]; f = -f
        if all(all(y > 0 for y in sp.Poly(sp.expand(x), *n).coeffs()) for x in cs if x != 0): continue
        c *= f
    return sp.expand(c)
_PRE = {}
def _prep(key, F):
    pre = []
    for fi, (mono, c) in enumerate(F):
        labs = sorted({v for v in mono if v[0] != "u"}, key=str)
        syms = sorted([x for x in c.free_symbols if x != CN.W], key=str); info = []
        for s_ in syms:
            st = str(s_)
            if st[0] == "k": info.append(("kap", int(st[1:]), None)); continue
            kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; tt, lab = st[1:].split("_"); info.append((kind, int(tt), int(lab)))
        pre.append((fi, mono, labs, info, sp.lambdify([CN.W] + syms, c, "math")))
    return pre
def support_src(key, F, ns, combo, Wv):
    if key not in _PRE: _PRE[key] = _prep(key, F)
    pre = _PRE[key]; T_ = len(ns); P = CN.positions(ns, combo); sup = {}; src = {}; R = {}
    for t_, nn_ in enumerate(ns):
        R[("X", t_)] = range(nn_ + 1) if t_ == T_ - 1 else range(nn_); R[("KX", t_)] = range(nn_); R[("PX", t_)] = range(nn_)
    for fi, mono, labs, info, f in pre:
        for idx in itertools.product(*[R[(v[0], v[1])] for v in labs]):
            asg = dict(zip(labs, idx))
            if len({(v[0], v[1], i) for v, i in asg.items()}) < len(labs): continue
            vals = [P[("kap", tt)] if kind == "kap" else P[(kind, tt, asg[(kind, tt, lab)])] for kind, tt, lab in info]
            v = f(Wv, *vals)
            if abs(v) < 1e-12: continue
            key2 = tuple(sorted(((x[0], x[1], asg[x]) if x[0] != "u" else x) for x in mono))
            sup[key2] = v; src[key2] = (fi, asg)
    return sup, src
