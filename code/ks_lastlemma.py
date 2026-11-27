"""Last-letter lemma (exact): for y in [-(W+1)/(n+1), (W-n+1)/n] and W >= 2n, every last generator letter has
fb + eb*y >= 0 (so the dead condition is exactly: (n_L+1)|dlo| <= W+1 and n_L dhi <= W - n_L + 1)."""
import sympy as sp, pickle
from ks_tletters import STATES, W, n
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}; s_, m_ = sp.symbols("s m", nonnegative=True)
LAST = pickle.load(open("ks_tgens_last.pkl", "rb")); bad = []
def ent(Ld, p):
    for (x, y), v in Ld.items():
        if nm[x] == p and nm[y] == 'b': return sp.sympify(v)
    return sp.Integer(0)
for k, Ld in enumerate(LAST):
    fb, eb = ent(Ld, 'f'), ent(Ld, 'e')
    for y in (-(W + 1) / (n + 1), (W - n + 1) / n):
        num, den = sp.fraction(sp.together(fb + eb * y)); num = sp.expand(num.subs(W, 2 * n + s_).subs(n, 1 + m_)); den = sp.expand(den.subs(W, 2 * n + s_).subs(n, 1 + m_))
        ok = num == 0 or all(c >= 0 for c in sp.Poly(num * den, s_, m_).coeffs())
        if not ok: bad.append((k, y))
print("last-letter lemma open:", bad)
