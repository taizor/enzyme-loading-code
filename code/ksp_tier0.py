"""First-tier cases of Proposition 81 with the alternating carrier word: value of every single-variable first letter
against the canonical tail carried back to cut 0, symbolically.  Compares with Q_0 and prints the rest after the
substitution n_t = 1 + a_t, W = Wmin + s (Wmin = 2 max n - 1 is not symbolic; here: coefficient signs in (a, W)).
Usage: ksp_tier0.py T"""
import sys, pickle, sympy as sp
import ksp_tletters as TL
from ksp_rule import all_forms
T = int(sys.argv[1]); L = T - 1; W, n, b, c = sp.symbols("W n b c"); ns = sp.symbols(f"n0:{T}")
LET = pickle.load(open("ksp_vletters.pkl", "rb"))
L1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0), (1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]
r = sp.Matrix([x.subs({b: ns[L - 1], c: ns[L]}) for x in pickle.load(open("ksp_tailII.pkl", "rb"))])
def c0(ch, nv):
    Lt = [Lt for Lt, (vb, cc) in LET["mid"] if len(vb) == 1 and vb[0][0] == "C0" and cc == ch][0]
    M = sp.zeros(9, 9)
    for (si, so), e in Lt.items():
        if si in L1 and so in L1: M[L1.index(si), L1.index(so)] = e.subs(n, nv)
    return M
for t in range(L - 2, 0, -1):
    r = (c0(((1, 0), (0, 1)) if (L - 1 - t) % 2 == 0 else ((1, 0), (0, 0)), ns[t]) * r).applyfunc(sp.expand)
bf, df = all_forms(list(ns))[0]; Q0 = sp.expand((W + 1) ** 2 - bf * (W + 2) + df)
seen = {}
for Lt, (vb, ch) in LET["first"]:
    if len(vb) != 1: continue
    v = sp.Matrix([[Lt.get((TL.INIT, s), 0) for s in L1]]).subs(n, ns[0])
    if v == sp.zeros(1, 9): continue
    val = sp.expand((v * r)[0])
    key = str(val)
    if key in seen: continue
    seen[key] = 1
    tag = "== Q_0" if sp.expand(val - Q0) == 0 else ""
    if not tag:
        d = sp.expand(val - Q0); P = sp.Poly(d.subs({ns[i]: 1 + sp.Symbol(f"a{i}") for i in range(T)}), *([sp.Symbol(f"a{i}") for i in range(T)] + [W]))
        if all(cf >= 0 for cf in P.coeffs()): tag = "value - Q_0 has all coefficients >= 0 (in a_t = n_t - 1 and W)"
        else:
            A_ = [sp.Symbol(f"a{i}") for i in range(T)]; s_ = sp.Symbol("s"); res = []
            for name, shift in [("W = s", 0)] + [(f"W = 2 n_{i} - 1 + s", 2 * ns[i] - 1) for i in range(T)]:
                Pv = sp.Poly(sp.expand(val.subs(W, shift + s_)).subs({ns[i]: 1 + A_[i] for i in range(T)}), *(A_ + [s_]))
                if all(cf >= 0 for cf in Pv.coeffs()): res.append(name)
            F_ = all_forms(list(ns)); dv = sp.Poly(val, W).degree()
            for i in range(L - 1):
                Qi = (W + 1) ** 2 - F_[i][0] * (W + 2) + F_[i][1]
                for k in range(dv - 1):
                    Pd = sp.Poly(sp.expand(val - W ** k * Qi).subs({ns[j]: 1 + A_[j] for j in range(T)}), *(A_ + [W]))
                    if all(cf >= 0 for cf in Pd.coeffs()): res.append(f"value - W^{k} Q_{i} >= 0 coefficientwise"); break
            tag = "dominated: " + (", ".join(res) if res else "NO simple certificate")
    print(f"{vb[0][0]}:{ch}  {tag}", flush=True)
