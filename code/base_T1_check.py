"""Base case of the induction in Theorem 26: every hull vertex value of every universal formula of the ONE-tier cascade
(kinase E1, phosphatase P, one n-site cycle) is >= 0 for W >= n - 1 (coefficients nonnegative in m = n - 1, t = W - n + 1).
Needs univ_T1.pkl from:  python3 casc_univ_se.py 1 P univ_T1.pkl 1
Result (Nov 1): 16 formulas, 17 distinct vertex values, 0 failing."""
import pickle, itertools, sympy as sp
d = pickle.load(open("univ_T1.pkl", "rb"))["formulas"]
W = sp.Symbol("W"); n = sp.Symbol("n", positive=True); m, t = sp.symbols("m t")
sig = None
for mono, c in d:
    if set(mono) == {("u", "E1"), ("u", "P"), ("X", 0, 1)}: sig = sp.sign(sp.sympify(c).subs(W, 1))
vals = set()
for mono, c in d:
    e = sp.sympify(c) * sig; syms = sorted([s for s in e.free_symbols if s != W], key=str)
    for corner in itertools.product(*[((-1, n - 1) if str(s)[0] == "q" else (0, n)) for s in syms]):
        vals.add(sp.expand(e.subs(dict(zip(syms, corner)))))
bad = [v for v in vals if v != 0 and any(c < 0 for c in sp.Poly(sp.expand(v.subs({n: 1 + m, W: m + t})), m, t).coeffs())]
print(f"one tier: {len(d)} formulas, sigma {sig}, {len(vals)} distinct vertex values, failing at W = n - 1 + t: {len(bad)}")
