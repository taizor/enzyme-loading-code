"""Symbolic value of a named connected word (first | mid ... | last), sizes symbolic n0..nL.  Used for the canonical
words of the classes that rise below L-2.  Usage: ksp_word_sym.py 'name|name|...|name' [numeric sizes to substitute]"""
import sys, pickle
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
n, W = A.n, A.W
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch)
FIRST = {nm(vb, ch): Lt for Lt, (vb, ch) in A.LET["first"]}
MIDL = {nm(vb, ch): Lt for Lt, (vb, ch) in A.LET["mid"]}
LAST2 = {nm(*p): c for p, c in pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]}
ST2 = B.ST2
def value(names):
    L = len(names) - 1; ns = sp.symbols(f"n0:{L + 1}", positive=True)
    vec = {so: sp.sympify(e).subs(n, ns[0]) for (si, so), e in FIRST[names[0]].items() if si == TL.INIT}
    for t in range(1, L):
        new = {}
        for (si, so), e in MIDL[names[t]].items():
            if si in vec: new[so] = new.get(so, 0) + vec[si] * sp.sympify(e).subs(n, ns[t])
        vec = {k: sp.expand(v) for k, v in new.items()}
    tot = 0
    for jdx, e in LAST2[names[L]].items():
        st = ST2[jdx]
        if st in vec: tot += vec[st] * sp.sympify(e).subs(n, ns[L])
    return sp.factor(tot), ns
if __name__ == "__main__":
    names = [s.strip() for s in _a[1].split("|")]; v, ns = value(names)
    print("value =", v)
    if len(_a) > 2:
        vals = [int(x) for x in _a[2].split(",")]; p = sp.Poly(sp.expand(v.subs(dict(zip(ns, vals)))), W)
        print("at sizes", vals, ":", sp.factor(p.as_expr()), " real roots:", [round(float(r), 4) for r in sp.real_roots(p)])
