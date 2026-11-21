"""Lemma 71 checks (levels).  Level of a state = kL + pL + uL (number of the shared laws K, P, U_t covered at the cut).
(1) every vertex letter with k variables moves every state from level s to level s + k - 1;
(2) entries into the level-0 state '-|-' come only from '-|-' and from f = U|t, and are positive (n >= 1, W >= 2n-1);
(3) entries into f come only from f and '-|-', and are positive;  (4) final -> final entries are positive.
Usage: ksp_levels.py"""
import pickle, sympy as sp
import ksp_tletters as TL
W, n, a, s = sp.symbols("W n a s")
LET = pickle.load(open("ksp_vletters.pkl", "rb"))
def pos(e):
    p = sp.Poly(sp.expand(sp.sympify(e).subs(W, 2 * n - 1 + s).subs(n, 1 + a)), a, s)
    return all(c > 0 for c in p.coeffs() if c != 0) and not p.is_zero
lev = lambda st: st[0] + st[1] + st[2]
Z, F, FIN = (0, 0, 0, 0, 0, 0), TL.INIT, TL.FINAL
ok = True
for typ, lets in LET.items():
    bad = [0, 0, 0, 0]
    for Lt, (vb, ch) in lets:
        k = len(vb)
        for (si, so), e in Lt.items():
            if lev(so) != lev(si) + k - 1: bad[0] += 1
            if so == Z and (si not in (Z, F) or not pos(e)): bad[1] += 1
            if so == F and (si not in (Z, F) or not pos(e)): bad[2] += 1
            if so == FIN and si == FIN and not pos(e): bad[3] += 1
    ok &= not any(bad)
    print(f"{typ}: {len(lets)} letters; violations of (1) {bad[0]}, (2) {bad[1]}, (3) {bad[2]}, (4) {bad[3]}")
print("ALL OK" if ok else "FAILED")
