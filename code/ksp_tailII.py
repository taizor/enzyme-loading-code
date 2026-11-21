"""The canonical tail of family F1 (suffix II of Theorem 68) as a level-1 right vector, symbolic in b = n_{L-1},
c = n_L, W:  tier L-1: C0 at (b,0) + FC at (0,b), kappa (0,b);  tier L: C0 at (c,0) + C1 at (0,0).
Rows: U = (f, e1, e2), K = (c, d1, d2), P = (p, q1, q2).  Usage: ksp_tailII.py"""
import pickle, sympy as sp
import ksp_tletters as TL
W, n, b, c = sp.symbols("W n b c"); LET = pickle.load(open("ksp_vletters.pkl", "rb"))
L1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0), (1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]
L2 = [s for s in TL.STATES if s[0] + s[1] + s[2] == 2]
def find(typ, kinds, ch):
    for Lt, (vb, cc) in LET[typ]:
        if tuple(v[0] for v in vb) == kinds and cc == ch: return Lt
rise = find("mid", ("C0", "FC"), ((1, 0), (0, 1), (0, 1))); last = find("last", ("C0", "C1"), ((1, 0), (0, 0)))
col = {s: last[(s, TL.FINAL)].subs(n, c) for s in L2 if (s, TL.FINAL) in last}
r = []
for s in L1:
    r.append(sp.factor(sum(rise[(s, t)].subs(n, b) * col[t] for t in L2 if (s, t) in rise and t in col)))
names = ["s_f", "s_U1", "s_U2", "s_c", "s_K1", "s_K2", "s_p", "s_P1", "s_P2"]
for nm_, x in zip(names, r): print(f"{nm_:5s} = {x}")
pickle.dump(r, open("ksp_tailII.pkl", "wb"))
