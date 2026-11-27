"""Mechanisms for a kinase on EVERY tier: at sizes where a form is critical, take the minimizing hull-vertex letter
sequence (ks_allW2), rebuild its monomial and vertex, compute the universal coefficient symbolically (kshare_univ), and
run the depth-weight competitor test (Lemma 44).  Usage: ks_mech_all.py n0,n1,... [...]"""
import sys, pickle, sympy as sp, symengine as se
import numpy as np
import kshare_univ as U
from ks_allW2 import sides, minpair
from ks_allW import num_letters
from ks_depth_lib import check
D = pickle.load(open("ks_tletters_vert.pkl", "rb"))
def rebuild(T, seq):
    mono = []; vert = {}
    for t, li in enumerate(seq):
        typ = "first" if t == 0 else ("last" if t == T - 1 else "mid")
        vb, subs = D[typ + "_prov"][li]
        for kind, lab in vb:
            if kind == "uF": mono.append(("u", f"F{t}"))
            elif kind == "uT": mono.append(("u", f"T{t}"))
            elif kind == "uK": mono.append(("u", "K"))
            elif kind == "X": mono.append(("X", t, lab + 1))
            elif kind == "FC": mono.append(("FC", t, lab + 1))
            else: mono.append(("C", t, int(kind[1]), lab + 1))
        for k, v in subs.items():
            head, rest = k.split("_", 1); j = int(head[-1])          # p0 / y0 / y1
            if rest == "kap": name = f"k{t}_{j}"
            else:
                kind, lab = rest[:-1], int(rest[-1]) + 1
                name = {"X": f"x{t}_{lab}", "FC": f"f{t}_{lab}"}.get(kind, f"c{kind[1:]}{t}_{lab}" if kind.startswith("C") else None) + f"_{j}"
            vert[name] = v.replace("n", f"n{t}")
    return tuple(sorted(mono, key=str)), vert
for arg in sys.argv[1:]:
    ns = [int(x) for x in arg.split(",")]; T = len(ns); S = set(range(T)); Sx = U.setup(T, S)
    typ = lambda t: "first" if t == 0 else ("last" if t == T - 1 else "mid")
    FL = [num_letters(typ(t), ns[t]) for t in range(T)]
    # threshold by bisection, then the critical sequence just below
    lo, hi = 0.0, 1.0
    neg = lambda Wv: minpair(*sides(ns, Wv, FL)[::2])[0] < -1e-10
    while neg(hi): lo, hi = hi, hi * 2
    for _ in range(36):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if neg(mid) else (lo, mid)
    v, sl, r, sr = sides(ns, hi * 0.9995, FL); _, i, j = minpair(v, r); seq = sl[i] + sr[j]
    mono, vert = rebuild(T, seq)
    e = U.symbolic(Sx, mono, U.Rows(Sx)); sub = {}
    for s in e.free_symbols:
        st = str(s)
        if st != "W": sub[s] = se.sympify(vert.get(st, "0"))
    val = sp.factor(sp.sympify(str(se.expand(e.subs(sub)))))
    print(f"ns = {ns}: W* ~ {hi:.4f}\n   target {mono}\n   vertex coefficient {val}\n   competitor test: {check(Sx, mono)}", flush=True)
