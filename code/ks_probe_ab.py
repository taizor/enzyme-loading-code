"""Mechanism targets for a kinase on tiers a < b of a T-tier path (S = {a, b}): the span target of Theorem 35 (tier a
uses its K route, as tier 0 does for S = {0, L}) times the outside reference parts (upstream: u_E, u_F_s, u_T_s;
downstream: u_F_s, X_s).  Coefficient computed symbolically and evaluated at the straight-path vertex.
Also the lone-tier target of an outside tier t (value W - (n_t - 1) expected).
Usage: ks_probe_ab.py T a b"""
import sys, sympy as sp, symengine as se
import kshare_univ as U
T, a, b = map(int, sys.argv[1:4]); L = T - 1; S = {a, b}; Sx = U.setup(T, S); m = Sx["m"]
ns = sp.symbols(f"n0:{T}")
def kroute(t): return Sx["kin"][t].index("K")
def outside_parts(skip=None):
    mono = []
    if 0 not in S: mono.append(("u", "E"))
    for s in range(T):
        if a <= s <= b or s == skip: continue
        mono.append(("u", f"F{s}"))
        if s < a: mono.append(("u", f"T{s}"))
        else: mono.append(("X", s, 1))
    return mono
def corner(t, along):          # 'end' along route r, or start
    if m[t] == 1: return (ns[t],) if along is not None else (0,)
    if along is None: return (0, 0)
    return (ns[t], 0) if along == 0 else (0, ns[t])
def span_target(i, fam):
    mono = outside_parts(); vert = {}
    for t in range(a, b + 1):
        if t != i or fam == "odd": mono.append(("u", f"F{t}"))
        main = kroute(t) if t == a else 0                  # tier a: its K route; others: the upstream-kinase route
        if t == i:
            mono.append(("X", t, 1))
            if fam == "odd": vert[f"x{t}_1"] = corner(t, main); vert[f"k{t}"] = corner(t, None)
            else:
                mono.append(("FC", t, 1)); vert[f"x{t}_1"] = corner(t, None); vert[f"f{t}_1"] = corner(t, main); vert[f"k{t}"] = corner(t, main)
        else:
            mono.append(("C", t, main, 1)); vert[f"c{main}{t}_1"] = corner(t, main); vert[f"k{t}"] = corner(t, None)
        if t == b:
            mono.append(("C", t, kroute(t), 1)); vert[f"c{kroute(t)}{t}_1"] = corner(t, main) if (fam == "even" and t == i) else corner(t, None)
    return tuple(sorted(mono, key=str)), vert
def evaluate(mono, vert):
    e = U.symbolic(Sx, mono, U.Rows(Sx)); sub = {}
    for s in e.free_symbols:
        st = str(s)
        if st == "W": continue
        head, j = st.rsplit("_", 1)
        sub[s] = se.sympify(str(vert[head][int(j)])) if head in vert else 0
    return sp.factor(sp.sympify(str(se.expand(e.subs(sub)))))
Tp = b - a + 1; fam = "odd" if Tp % 2 else "even"
for i in range(a, b + 1):
    mono, vert = span_target(i, fam)
    if len(mono) != Sx["D"]: print("size mismatch", len(mono), Sx["D"]); continue
    P = sp.prod([ns[j] + 1 for j in range(a, b + 1) if j != i]); eps = 0 if Tp % 2 else 1
    K = sp.expand(ns[i] * (P + eps) - 1); v = evaluate(mono, vert); W = sp.Symbol("W")
    ok = sp.simplify(v - (W - K)) == 0 or sp.simplify(v - (W + 1) * (W - K)) == 0
    print(f"span tier {i} ({fam}): value {v}   matches the conjectured form: {ok}", flush=True)
# ---- lone outside tiers ----
def lone_target(t):
    mono = []
    if 0 not in S and t != 0: mono.append(("u", "E"))
    for s in range(T):
        if a <= s <= b: continue
        if s == t: continue
        mono.append(("u", f"F{s}"))
        if s < a:
            if not (t < a and s == t - 1): mono.append(("u", f"T{s}"))
        else: mono.append(("X", s, 1))
    vert = {}
    if t < a:      # X_t with the upstream-kinase complex C_t (law U_t + U_{t-1}, or + E for t = 0) and u_F_t
        mono += [("u", f"F{t}"), ("X", t, 1), ("C", t, 0, 1)]; vert[f"x{t}_1"] = (ns[t],); vert[f"c0{t}_1"] = (0,); vert[f"k{t}"] = (0,)
    else:          # C_t with FC_t (laws U_t, F_t)
        mono += [("C", t, 0, 1), ("FC", t, 1)]; vert[f"c0{t}_1"] = (0,); vert[f"f{t}_1"] = (ns[t],); vert[f"k{t}"] = (0,)
    mono += [("u", "K")] + [("u", f"F{s}") for s in range(a, b + 1)] + [("u", f"T{s}") for s in range(a, b)]
    mono.append(("X", b, 1) if b == L else ("u", f"T{b}"))
    if b < L and t == b + 1: pass
    return tuple(sorted(mono, key=str)), vert
for t in range(T):
    if a <= t <= b: continue
    mono, vert = lone_target(t)
    if len(mono) != Sx["D"]: print("lone", t, "size mismatch", len(mono), Sx["D"]); continue
    print(f"lone tier {t}: value {evaluate(mono, vert)}", flush=True)
