"""Mechanism family for K on every tier, all T: background letters G0 (tier 0), H (t = L-1 mod 2 after the target, t odd
before it), G otherwise, last tier Z; the target tier gets an X-letter.  The vertex coefficient is the product of the
6x6 letters; compare with the rule of Conjecture 51.  Usage: ks_family.py Tmax"""
import sys, pickle, sympy as sp
from ks_mech_collect import desc
D = pickle.load(open("ks_tletters_vert.pkl", "rb")); W, n = sp.symbols("W n")
IDXD = {}
for typ in ("first", "mid", "last"):
    for li, (vb, subs) in enumerate(D[typ + "_prov"]): IDXD.setdefault((typ, desc(vb, subs)), li)
NAMES = {"G0": ("first", "{C0n,uF}k0"), "H": ("mid", "{C0n0,FC00}k0n"), "G": ("mid", "{C0n0,uF}k00"), "Z": ("last", "{C0n0,C100,uF}"),
         "XF1": ("first", "{FCn,Xn}k0"), "XF2": ("first", "{FCn,X0}kn"),
         "X1": ("mid", "{FC00,Xn0}k0n"), "X2": ("mid", "{FC00,X0n}kn0"), "X3": ("mid", "{FCn0,X00}kn0"),
         "Hp": ("mid", "{C10n,FC00}kn0"), "X4": ("mid", "{FCn0,Xn0}k00"), "XL1": ("last", "{C1n0,FC00,X0n}"), "XL2": ("last", "{C100,FCn0,Xn0}")}
for k, v in NAMES.items(): assert v in IDXD, (k, v)
import flint
def valuef(T, word):
    ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = ctx.gens()
    def fl(e, t):
        p = sp.Poly(sp.expand(e), n, W); out = ctx.from_dict({})
        for (a, b), c in p.terms(): out += int(c) * G[t] ** a * G[T] ** b
        return out
    vec = {(0, 1, 0, 1): ctx.from_dict({}) + 1}
    for t, name in enumerate(word):
        typ, ds = NAMES[name]; Ld = D[typ][IDXD[(typ, ds)]]; nxt = {}
        for (si, so), e in Ld.items():
            if si in vec: nxt[so] = nxt.get(so, 0) + vec[si] * fl(e, t)
        vec = nxt
    return vec.get((1, 1, 1, 1), ctx.from_dict({})), ctx
def value(T, word):
    ns = sp.symbols(f"n0:{T}"); ctx = flint.fmpz_mpoly_ctx.get(tuple(f"n{t}" for t in range(T)) + ("W",), "lex"); G = ctx.gens()
    def fl(e, t):
        p = sp.Poly(sp.expand(e), n, W); out = ctx.from_dict({})
        for (a, b), c in p.terms(): out += int(c) * G[t] ** a * G[T] ** b
        return out
    vec = {(0, 1, 0, 1): ctx.from_dict({}) + 1}
    for t, name in enumerate(word):
        typ, ds = NAMES[name]; Ld = D[typ][IDXD[(typ, ds)]]; nxt = {}
        for (si, so), e in Ld.items():
            if si in vec: nxt[so] = nxt.get(so, 0) + vec[si] * fl(e, t)
        vec = nxt
    v = vec.get((1, 1, 1, 1), 0)
    return sp.sympify(str(v).replace("^", "**"), locals={**{f"n{t}": ns[t] for t in range(T)}, "W": W}), ns
def rule_poly(T, i, ns):
    L = T - 1; P = lambda k: sp.prod([ns[m] + 1 for m in range(k, T)])
    B = {-1: 0}
    for t in range(T): B[t] = ns[0] if t == 0 else (ns[t] + 1) * B[t - 1] + (2 if t % 2 else 1) * ns[t]
    A = sum(ns[j] * P(j + 1) for j in range(i + 1, T) if (j - (L - 1)) % 2 == 0)
    if T % 2: return W - (ns[i] * (B[i - 1] + 1 + i % 2) * P(i + 1) + A - 1)
    if i % 2: return W - (ns[i] * (B[i - 1] + 2) * P(i + 1) + A - 1)
    Kp = ns[i] * ((B[i - 1] + 1) * P(i + 1) + 1) + A - 1
    return sp.expand((W + 1) * (W - Kp) + ns[i] * A)
def word(T, i, xl):
    L = T - 1; w = []
    for t in range(T):
        if t == i: w.append(xl); continue
        if t == 0: w.append("G0"); continue
        if t == L: w.append("Z"); continue
        if t > i: w.append("H" if (t - (L - 1)) % 2 == 0 else "G")
        else: w.append("H" if t % 2 else "G")
    return w
for T in range(3, int(sys.argv[1]) + 1):
    for i in range(T):
        opts = ["XF1" if T % 2 else "XF2"] if i == 0 else (["XL2" if T % 2 else "XL1"] if i == T - 1 else ([("X1" if i % 2 else "X4")] if T % 2 else [("X2" if i % 2 else "X3")]))
        res = []
        for xl in opts:
            vf, ctx = valuef(T, word(T, i, xl)); rp = rule_poly(T, i, sp.symbols(f"n0:{T}"))
            G = ctx.gens(); env = {f"n{t}": G[t] for t in range(T)}; env["W"] = G[T]
            rpf = eval(str(sp.expand(rp)).replace("^", "**"), {}, env)
            try:
                q = vf / rpf; ok = q * rpf == vf and q != 0
            except Exception: ok = False
            if ok:
                c, fac = q.factor(); cof = " * ".join(f"({f})" + (f"^{e}" if e > 1 else "") for f, e in fac)
                res.append(f"{xl}: divisible, cofactor {c} {cof}")
            else: res.append(f"{xl}: -")
        print(f"T={T} tier {i}: " + "; ".join(res), flush=True)
