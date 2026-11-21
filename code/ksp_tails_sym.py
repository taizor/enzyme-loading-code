"""Canonical tails of the families as level-1 right vectors, symbolic in b = n_{L-1}, c = n_L, W (Theorem 68 suffixes):
 II  (F1):        L-1: C0 (b,0) + FC (0,b), kappa (0,b);   L: C0 (c,0) + C1 (0,0)
 Ie  (F3, even T): L-1: X (0,0) + FC (b,0), kappa (b,0);    L: C0 (c,0) + C1 (0,0)
 Io  (F3, odd T):  L-1: X (b,0) + FC (0,b), kappa (0,b);    L: C0 (c,0) + C1 (0,0)
 IV  (F2, odd T):  L-1: C0 (b,0) + FC (0,b), kappa (0,b);   L: X (c,0) + C1 (0,0)
 VI  (F2, even T, extra form): L-1: C0 (b,0) + C1 (0,0), kappa (0,0);  L: FC (0,c) + X (c,0)
Writes ksp_tail_<name>.pkl and prints the rows."""
import pickle, sympy as sp
import ksp_tletters as TL
W, n, b, c = sp.symbols("W n b c"); LET = pickle.load(open("ksp_vletters.pkl", "rb"))
L1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0), (1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]
L2 = [s for s in TL.STATES if s[0] + s[1] + s[2] == 2]
def find(typ, spec):
    """spec: dict kind -> corner; mid also 'kappa'"""
    for Lt, (vb, cc) in LET[typ]:
        kinds = [v[0] for v in vb]
        if sorted(kinds) != sorted(k for k in spec if k != "kappa"): continue
        ok = all(cc[i] == spec[k] for i, k in enumerate(kinds)) and (typ == "last" or cc[len(kinds)] == spec["kappa"])
        if ok: return Lt
    raise KeyError(spec)
TAILS = {"II": ({"C0": (1, 0), "FC": (0, 1), "kappa": (0, 1)}, {"C0": (1, 0), "C1": (0, 0)}),
         "Ie": ({"X": (0, 0), "FC": (1, 0), "kappa": (1, 0)}, {"C0": (1, 0), "C1": (0, 0)}),
         "Io": ({"X": (1, 0), "FC": (0, 1), "kappa": (0, 1)}, {"C0": (1, 0), "C1": (0, 0)}),
         "IV": ({"C0": (1, 0), "FC": (0, 1), "kappa": (0, 1)}, {"X": (1, 0), "C1": (0, 0)}),
         "VI": ({"C0": (1, 0), "C1": (0, 0), "kappa": (0, 0)}, {"FC": (0, 1), "X": (1, 0)})}
names = ["s_f", "s_U1", "s_U2", "s_c", "s_K1", "s_K2", "s_p", "s_P1", "s_P2"]
if __name__ == "__main__":
    for nm_, (ms, ls) in TAILS.items():
        rise = find("mid", ms); last = find("last", ls)
        col = {s: last[(s, TL.FINAL)].subs(n, c) for s in L2 if (s, TL.FINAL) in last}
        r = [sp.factor(sum(rise[(s, t)].subs(n, b) * col[t] for t in L2 if (s, t) in rise and t in col)) for s in L1]
        pickle.dump(r, open(f"ksp_tail_{nm_}.pkl", "wb")); print("==", nm_)
        for a, x in zip(names, r): print(f"   {a:5s} = {x}")
