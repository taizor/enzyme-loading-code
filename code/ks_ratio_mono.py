"""Monotonicity lemma for the crude box bound: every ratio used is nonincreasing in W for W >= 2n - 1 (n >= 1):
 carriers: |dd|/cc, |dc|/cc, |ee|/cc, ff/cc, |fe|/cc;  last letters (cb > 0): |db|/cb, |eb|/cb, fb/cb;
 entering letters (mid 17-26, first 3-7): |ec|/fc, |fd|/fc, ff/fc, |fe|/fc, |ee|/fc.
Checked by d/dW of the ratio: numerator of the derivative <= 0 with W = 2n - 1 + s, n = 1 + m (nonpositive coefficients)."""
import sympy as sp, pickle
from ks_tletters import STATES, W, n
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}; s_, m_ = sp.symbols("s m", nonnegative=True)
L = {x: pickle.load(open(f"ks_tgens_{x}.pkl", "rb")) for x in ("first", "mid", "last")}
def ent(Ld, k):
    for (a, b), v in Ld.items():
        if nm[a] + nm[b] == k: return sp.sympify(v)
    return sp.Integer(0)
def nonincreasing(num, den):
    if num == 0: return True
    # sign of num/den on the region: use |num|/den with the sign fixed at a sample point
    sg = sp.sign((num / den).subs({n: 2, W: 7}))
    r = sp.together(sg * num / den); d = sp.together(sp.diff(r, W)); a, b = sp.fraction(d)
    a = sp.expand(a.subs(W, 2 * n - 1 + s_).subs(n, 1 + m_)); b = sp.expand(b.subs(W, 2 * n - 1 + s_).subs(n, 1 + m_))
    if a == 0: return True
    pa = sp.Poly(a, s_, m_); pb = sp.Poly(b, s_, m_)
    okb = all(c >= 0 for c in pb.coeffs()); return okb and all(c <= 0 for c in pa.coeffs())
bad = []
for k in range(7, 17):
    Ld = L["mid"][k]; cc = ent(Ld, 'cc')
    for key in ("dd", "dc", "ee", "ff", "fe"):
        if not nonincreasing(ent(Ld, key), cc): bad.append(("carrier", k, key))
for k, Ld in enumerate(L["last"]):
    cb = ent(Ld, 'cb')
    if cb == 0: continue
    for key in ("db", "eb", "fb"):
        if not nonincreasing(ent(Ld, key), cb): bad.append(("last", k, key))
for typ, rng in (("mid", range(17, 27)), ("first", range(3, 8))):
    for k in rng:
        Ld = L[typ][k]; fc = ent(Ld, 'fc')
        for key in ("ec", "fd", "ff", "fe", "ee"):
            if not nonincreasing(ent(Ld, key), fc): bad.append((typ, k, key))
print("ratios not certified nonincreasing:", bad)
