"""Exact check of the split identity: for a tight chain whose last X/PX middle tier is p, C = a * C_right(y), where C_right
is the chain on tiers p..T-1 with left vector [1, -y, 0, 0] (X, y = xi_p x) or [1, 1 - y, 1, W + 1 - y] (PX, y = eta_p x),
x = u_{p-1}/a, u = a + b.  Random sequences, symbolic n and W.  Usage: split_check.py T trials"""
import sys, random, pickle, sympy as sp
T = int(sys.argv[1]); TR = int(sys.argv[2]); random.seed(4)
W = sp.Symbol("W"); n = sp.symbols(f"n0:{T}")
LV, RV = pickle.load(open(f"tight_T{T}_bnd.pkl", "rb"))
def A(k, xi):
    if k == "X": return sp.Matrix([[1, -xi, 0, 0], [0, -xi, 0, 0], [0] * 4, [0] * 4])
    if k == "KX": return sp.Matrix([[1, -xi, 0, 0], [0, -(xi + 1), 0, 0], [0, 0, -1, xi], [0, 0, 0, W + xi + 1]])
    return sp.Matrix([[1, -xi, 1, W - xi], [0, -(xi + 1), 0, -(xi + 1)], [0] * 4, [0] * 4])
bad = 0
for tr in range(TR):
    seq = [(random.choice(["X", "KX", "PX"]), random.choice([1, -1])) for _ in range(T - 2)]
    ps = [i for i, (k, s) in enumerate(seq) if k != "KX"]
    if not ps: continue
    p = ps[-1]; l = sp.Matrix([random.choice(LV)]); r = sp.Matrix(random.choice(RV))
    xis = [(s * n[i + 1] if k != "PX" else s * n[i + 1] - 1) for i, (k, s) in enumerate(seq)]
    v = l
    for i, (k, s) in enumerate(seq): v = v * A(k, xis[i])
    C = sp.expand((v * r)[0])
    pre = l
    for i in range(p): pre = pre * A(seq[i][0], xis[i])
    a = pre[0]; x = (pre[0] + pre[1]) / a
    k = seq[p][0]; y = sp.Symbol("y")
    lr = sp.Matrix([[1, -y, 0, 0]]) if k == "X" else sp.Matrix([[1, 1 - y, 1, W + 1 - y]])
    vv = lr
    for i in range(p + 1, T - 2): vv = vv * A(seq[i][0], xis[i])
    Cr = (vv * r)[0]
    yv = xis[p] * x if k == "X" else (xis[p] + 1) * x
    if sp.simplify(C - a * Cr.subs(y, yv)) != 0: bad += 1
print(f"T = {T}: split identity failures {bad}")
