"""Exact check of the REDUCTION for non-tight formulas (one phosphatase):
   sigma_T * formula(m) == clamped(m_c) * sigma_T' * formula_T'(m_s)
at the first cut t where   N_t = t+1  (left clamped; standard sub-path = tiers t+1..T-1, input kinase K_{t+1})
                       or  N_t + I_t = t+3  (right clamped; standard sub-path = tiers 0..t, u_{K_{t+1}} = free X^t at kappa_t).
clamped(.) is computed from the clamped block alone (rows e0,F_0..F_{t-1} / cols y_0..y_t, or rows F_{t+1}.. / cols y_{t+2}..)
and is checked to equal the product of local tier factors from the table in the notes.
Usage: reduction_check.py T formulas.pkl [limit]"""
import sys, pickle, itertools, re, sympy as sp, symengine as se
from collections import Counter
from casc_univ import setup
from casc_univ_se import se_rows, coefficient_se
T = int(sys.argv[1]); F = pickle.load(open(sys.argv[2], "rb"))["formulas"]; LIM = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
W = sp.Symbol("W")
ENG = {}
def eng(Tp):
    if Tp not in ENG:
        S = setup(Tp, ["P"] * Tp); R = se_rows(S); ENG[Tp] = (S, R, sig(S, R))
    return ENG[Tp]
def sig(S, R):
    for us in itertools.combinations(S["enz"], S["D"] - 1):
        c = coefficient_se(S, R, tuple(("u", E) for E in us) + (("X", S["T"] - 1, 1),))
        if c != 0: return 1 if float(c.subs({se.Symbol("W"): 1})) > 0 else -1
def N(m, t):
    return (sum(1 for v in m if v[0] != "u" and v[1] <= t) + sum(1 for v in m if v == ("u", "E1"))
            + sum(1 for v in m if v[0] == "u" and v[1][0] == "K" and int(v[1][1:]) <= t))
def I(m, t): return int(("u", "P") in m) + int(("u", f"K{t + 1}") in m)
def cut(m):
    for t in range(T - 1):
        if N(m, t) == t + 1: return t, "Lc"
        if N(m, t) + I(m, t) == t + 3: return t, "Rc"
    return None
SYM = {"X": "x", "KX": "p", "PX": "q"}
def pos_sym(v): return sp.Symbol(f"{SYM[v[0]]}{v[1]}_{v[2]}")
def kap(t): return sp.Symbol(f"k{t}")
# ---- clamped block: generic small Cauchy-Binet in the (law: e0,F_s,e1 / row: y_s,w) coordinates ----
def obj(v, xi):
    """list of (W-power, law dict, row dict) options of variable v; xi = its deviation (sympy)."""
    if v[0] == "u":
        E = v[1]
        if E == "P": return [(0, {"e1": 1}, {"w": 1})]
        s = 0 if E == "E1" else int(E[1:])
        return [(0, {("F", s - 1): 1}, {("y", s): 1})]
    kind, t = v[0], v[1]
    law = {("F", t): 1}
    if kind == "KX": law[("F", t - 1)] = 1
    if kind == "PX": law["e1"] = 1
    row = {("y", t): xi + (0 if kind == "X" else 1), "w": -xi, ("y", t + 1): 1}
    out = [(0, law, row)]
    if kind == "KX": out.append((1, {("F", t - 1): 1}, {("y", t): 1}))
    if kind == "PX": out.append((1, {"e1": 1}, {"w": 1}))
    return out
def block_value(vars_, xis, lrows, ccols):
    tot = 0
    opts = [obj(v, x) for v, x in zip(vars_, xis)]
    for ci in itertools.product(*[range(len(o)) for o in opts]):
        # a squared variable (same label twice) is one variable: count each unordered choice once
        if any(vars_[i] == vars_[j] and ci[i] > ci[j] for i in range(len(ci)) for j in range(i + 1, len(ci))): continue
        ch = [opts[i][k] for i, k in enumerate(ci)]
        L = sp.Matrix(len(lrows), len(ch), lambda i, j: ch[j][1].get(lrows[i], 0))
        R = sp.Matrix(len(ccols), len(ch), lambda i, j: ch[j][2].get(ccols[i], 0))
        if L.shape[0] != L.shape[1]: return None
        tot += W ** sum(o[0] for o in ch) * L.det() * R.det()
    return sp.expand(tot)
def xi_of(v, Tlast):
    if v[0] == "u": return 0
    return pos_sym(v) - (kap(v[1]) if v[1] < T - 1 else 0)
# local factor table (empty/full states), used as an independent check of the clamped value
def local_table(vs, xis):
    ks = sorted([v[0] if v[0] != "u" else "u" for v in vs])
    d = dict(zip([v[0] if v[0] != "u" else "u" for v in vs], xis))
    return ks, d
def sub_coef(Tp, mono_map, ren):
    S, R, sg = eng(Tp)
    c = coefficient_se(S, R, tuple(mono_map))
    e = sp.sympify(str(c)) * sg
    return sp.expand(e.subs(ren, simultaneous=True))
cnt = Counter(); bad = []; SH = Counter()
def tier_of(v):
    if v[0] != "u": return v[1]
    return 0 if v[1] == "E1" else int(v[1][1:])
def local_product(vs, typ, t):
    """tier-by-tier: state 'empty' (row F_{s-1}, col y_s still free) or 'full'; one tier = one small block."""
    if typ == "Lc": tiers = range(0, t + 1); state = "empty"; end = "empty"
    else: tiers = range(t + 1, T); state = "first"; end = "full"
    prod = sp.Integer(1); shapes = []
    for s_ in tiers:
        vv = [v for v in vs if tier_of(v) == s_]; xs = [xi_of(v, T) for v in vv]
        if state == "first":           # tier t+1 of a right-clamped block: only F_{t+1} / y_{t+2} are available
            if len(vv) == 0: state = "empty"; continue
            lr, cc, new = [("F", s_)], [("y", s_ + 1)], "full"
        elif state == "full":
            if len(vv) == 0: state = "empty"; continue
            lr, cc, new = [("F", s_)], [("y", s_ + 1)], "full"
        else:
            if len(vv) == 1: lr, cc, new = [("F", s_ - 1)], [("y", s_)], "empty"
            elif len(vv) == 2: lr, cc, new = [("F", s_ - 1), ("F", s_)], [("y", s_), ("y", s_ + 1)], "full"
            else: return sp.Integer(0), ["zero"]
        if typ == "Lc" and s_ == t and new == "full": return sp.Integer(0), ["zero"]
        if len(vv) != len(lr): return sp.Integer(0), ["zero"]
        f = block_value(vv, xs, lr, cc); prod *= f; state = new
        shapes.append((tuple(sorted(v[0] for v in vv)), state, str(sp.factor(f))))
    if state != end and not (typ == "Lc" and state == "empty"): return sp.Integer(0), ["zero"]
    return sp.expand(prod), shapes
sigT = eng(T)[2]
for idx, (m, c) in enumerate(F[:LIM]):
    cu = cut(m)
    if cu is None: cnt["tight/no cut"] += 1; continue
    t, typ = cu
    full = sp.expand(sp.sympify(c) * sigT)
    if typ == "Lc":
        left = [v for v in m if (v[0] != "u" and v[1] <= t) or v == ("u", "E1") or (v[0] == "u" and v[1][0] == "K" and int(v[1][1:]) <= t)]
        right = list(m); [right.remove(v) for v in left]
        lrows = ["e0" if s == -1 else ("F", s) for s in range(-1, t)]; lrows = [("F", -1)] + [("F", s) for s in range(t)]
        ccols = [("y", s) for s in range(t + 1)]
        cl = block_value(left, [xi_of(v, T) for v in left], lrows, ccols)
        Tp = T - t - 1; mono = []; ren = {}
        for v in right:
            if v[0] == "u":
                E = v[1]; mono.append(("u", "E1" if E == f"K{t + 1}" else ("P" if E == "P" else f"K{int(E[1:]) - t - 1}")))
            else:
                nv = (v[0], v[1] - t - 1, v[2]); mono.append(nv); ren[pos_sym(nv)] = pos_sym(v)
        for s in range(Tp - 1): ren[kap(s)] = kap(s + t + 1)
        sc = sub_coef(Tp, mono, ren)
    else:
        left = [v for v in m if (v[0] != "u" and v[1] <= t) or v[0] == "u" and (v[1] in ("E1", "P") or int(v[1][1:]) <= t + 1)]
        right = list(m); [right.remove(v) for v in left]
        lrows = [("F", s) for s in range(t + 1, T)]; ccols = [("y", s) for s in range(t + 2, T + 1)]
        cl = block_value(right, [xi_of(v, T) for v in right], lrows, ccols) if right else sp.Integer(1)
        Tp = t + 1; mono = []; ren = {}
        labs = [v[2] for v in left if v[0] == "X" and v[1] == t]; newlab = 9
        for v in left:
            if v == ("u", f"K{t + 1}"): mono.append(("X", t, newlab)); ren[sp.Symbol(f"x{t}_{newlab}")] = kap(t)
            else: mono.append(v)
        if Tp >= 2: pass
        sc = sub_coef(Tp, mono, ren) if not (labs and ("u", f"K{t + 1}") in left) else sp.Integer(0)
        # the sub-path's last tier has no kappa: its formula is translation invariant, positions stay as they are
    if cl is None: cnt["clamped block not square"] += 1; continue
    lp, shapes = local_product(left if typ == "Lc" else right, typ, t)
    cnt["local product " + ("==" if sp.expand(lp - cl) == 0 else "!=") + " clamped"] += 1
    for sh in shapes: SH[sh] += 1
    ok = sp.expand(full - cl * sc) == 0
    cnt[(typ, "OK" if ok else "MISMATCH")] += 1
    if not ok and len(bad) < 5: bad.append((m, t, typ, str(cl), str(full)[:120], str(sp.expand(cl * sc))[:120]))
    if idx % 500 == 0: print(idx, dict(cnt), flush=True)
print(f"T = {T}: {dict(cnt)}")
import re as _re
gen = Counter()
for (kinds, st, f), v in SH.items(): gen[(kinds, st, _re.sub(r"[xpq]\d+_\d+", "pos", _re.sub(r"k\d+", "kap", f)))] += v
for k, v in sorted(gen.items(), key=lambda kv: -kv[1]): print("   local factor", k, v)
for b in bad: print("  MISMATCH", b)
