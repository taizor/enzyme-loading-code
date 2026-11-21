"""Unsafe sides for ALL (n_up, n_down) from positions + one Newton-vertex weight (size-independent check).

x is free (rate constants follow from x and the one-way fluxes), so -det(L X R~) < 0 at some x > 0 as soon as a monomial
with negative coefficient is a vertex of the support.  Weights (support = universal patterns with a nonzero formula):
  doubly reversed: T = x_A0 x_E1:A_{n-1} x_K:B0 x_P:B_m;  w = 3 [A0] + [E1:A_{n-1}] + [K:B0] - [P:B_m] - 3 (all else)
  forward:         T = u1 x_B0 x_P:A1 x_P:B_m;            w = 3 [u1] + 3 [B0] - [P:A1] + [P:B_m] - 3 (all else)
Any monomial with a slot of weight -3 has weight <= 2 (resp. 4) < 4 (resp. 6); it remains to check the all-special
multisets with weight >= w(T).  Degrees: x_A, x_B, u's <= 1 (own column only); complexes <= 2 (own + enzyme column).
Also evaluates the coefficient of T at the vertex combo for symbolic n, m."""
import itertools, pickle, sympy as sp
from univ_coef import canon, coefficient, W, kap, pos
F = {m for m, _ in pickle.load(open("univ_formulas.pkl", "rb"))}
MAXDEG = {"A": 1, "B": 1, "u1": 1, "uP": 1, "uK": 1, "EA": 2, "PA": 2, "KB": 2, "PB": 2}
def check(special, target, name):
    tw = sum(special[v] for v in target); bad = []
    for ms in itertools.combinations_with_replacement(sorted(special, key=str), 4):
        typ = lambda v: v if isinstance(v, str) else v[0]
        if any(ms.count(v) > MAXDEG[typ(v)] for v in set(ms)): continue
        wt = sum(special[v] for v in ms)
        if wt >= tw and tuple(sorted(ms, key=str)) != tuple(sorted(target, key=str)):
            # the special variables are distinct species, so the multiset is a pattern with one label per species
            if canon(ms) in F: bad.append((ms, wt))
    print(f"{name}: w(T) = {tw}; competing all-special monomials in the support: {bad if bad else 'none'};"
          f" T in support: {canon(tuple(target)) in F}")
check({("A", 1): 3, ("EA", 1): 1, ("KB", 1): 1, ("PB", 1): -1}, [("A", 1), ("EA", 1), ("KB", 1), ("PB", 1)], "doubly reversed")
check({"u1": 3, ("B", 1): 3, ("PA", 1): -1, ("PB", 1): 1}, ["u1", ("B", 1), ("PA", 1), ("PB", 1)], "forward")
# coefficients of T at the vertex combos (symbolic n, m)
n, m = sp.symbols("n m")
c = coefficient((("A", 1), ("EA", 1), ("KB", 1), ("PB", 1)))
crr = sp.expand(c.subs({pos(("A", 1)): 0, pos(("EA", 1)): -n, kap: -n, pos(("KB", 1)): 0, pos(("PB", 1)): -m - 1}))
print("doubly reversed: coef(T) at V* =", sp.factor(crr), "; equals c_rr:",
      sp.expand(crr - (W**2 - (n - 1) * (m + 2) * W - (2 * n - 1) * (m + 1))) == 0)
c = coefficient((("B", 1), ("PA", 1), ("PB", 1), "u1"))
cf = sp.expand(c.subs({pos(("B", 1)): 0, pos(("PA", 1)): -1, kap: n, pos(("PB", 1)): m - 1}))
print("forward: coef(T) at the all-forward vertex =", cf, "; equals W - a:", sp.expand(cf - (W - m * (n + 2) + 1)) == 0)
