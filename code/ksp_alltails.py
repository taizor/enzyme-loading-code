"""All tails of the tail-rise class as level-1 right vectors, symbolic in b = n_{L-1}, c = n_L, W:
(two-variable generator letter on tier L-1: 144) x (level-2 last generator: 33).  Writes ksp_alltails.pkl:
list of (rise name, last name, kinds, [9 expanded sympy expressions]).  Usage: ksp_alltails.py"""
import sys, pickle, sympy as sp
sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
W, n, b, c = sp.symbols("W n b c"); LET = A.LET
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch)
L2 = [s for s in TL.STATES if s[0] + s[1] + s[2] == 2]
G2 = pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]
if __name__ == "__main__":
    out = []; print(len(L2), "level-2 states; sample generator:", G2[0])
    cols = []
    for prov, col in G2:
        cols.append((nm(*prov), tuple(sorted(v[0] for v in prov[0])), {L2[j] if isinstance(j, int) else j: sp.sympify(e).subs(n, c) for j, e in col.items()}))
    for k, (Lt, (vb, ch)) in enumerate(LET["mid"]):
        if len(vb) != 2 or k not in B.GM: continue
        rk = tuple(sorted(v[0] for v in vb)); rn = nm(vb, ch)
        ent = {}
        for (s, t), e in Lt.items():
            if s in A.L1 and t in L2: ent.setdefault(t, []).append((A.L1.index(s), e.subs(n, b)))
        for ln, lk, col in cols:
            r = [sp.Integer(0)] * 9
            for t, lst in ent.items():
                if t in col:
                    for i, e in lst: r[i] += e * col[t]
            out.append((rn, ln, (rk, lk), [sp.expand(x) for x in r]))
    pickle.dump(out, open("ksp_alltails.pkl", "wb")); print(len(out), "tails")
    import collections; print(collections.Counter(o[2] for o in out))
