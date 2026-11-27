"""Doubly-reversed vertex coefficient for SYMBOLIC n_up = n, n_down = m (positions are linear in n, m at the vertex)."""
import itertools, sympy as sp_
n, m, W = sp_.symbols("n m W")
V = lambda *v: sp_.Matrix([list(v)])
# positions: a_i = -i (A0: 0, K = A_n: -n), p_{n-1} = -n (E1:A_{n-1}), pb_0 = 0 (K:B0), qb_{m-1} = -m-1 (P:B_m)
T = {"E1": V(1, 0, 0, 0), "P": V(1, -1, 0, 0), "A0": V(-1, 0, 1, 0), "E1:Atop-1": V(0, -n, 1, 0), "K": V(-1, -n, 1, 0)}
D2 = T["K"] - T["P"]; uB = V(0, 0, 0, 1)
T["K:B0"] = 0 * D2 + uB; T["P:Bm"] = (-m - 1) * D2 + uB
law = {"E1": [1, 0, 0, 0], "P": [0, 1, 0, 0], "A0": [0, 0, 1, 0], "E1:Atop-1": [1, 0, 1, 0], "K": [0, 0, 1, 0],
       "K:B0": [0, 0, 1, 1], "P:Bm": [0, 1, 0, 1]}
mono = ["A0", "E1:Atop-1", "K:B0", "P:Bm"]; enz = {"E1:Atop-1": "E1", "K:B0": "K", "P:Bm": "P"}
tot = 0
for pick in itertools.product(*[(s, enz[s]) if s in enz else (s,) for s in mono]):
    Lm = sp_.Matrix([law[s] for s in pick]).T; Rm = sp_.Matrix.vstack(*[T[s] for s in pick])
    tot += Lm.det() * Rm.det() * W ** sum(1 for s, t in zip(mono, pick) if s != t)
c = sp_.expand(-tot)
print("coefficient:", sp_.factor(c))
target = W**2 - (n - 1) * (m + 2) * W - (2 * n - 1) * (m + 1)
print("equals W^2 - (n-1)(m+2)W - (2n-1)(m+1):", sp_.simplify(c - target) == 0)
