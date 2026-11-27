"""Validate cascade universal formulas against the FULL network determinant with symbolic rung coordinates.
Usage: python3 casc_validate.py formulas.pkl sizes(e.g. 1,1,1)"""
import sys, pickle, itertools, sympy as sp
from casc_pos import network, laws, LET
from casc_hull import load, W
path = sys.argv[1]; ns = [int(v) for v in sys.argv[2].split(",")]
d, T, F, sig = load(path); phos = d["phos"]
net = network(ns, phos); sp_ = net["sp"]; L = laws(net); D = L.shape[0]
# symbolic positions per tier
pos = []; syms = []
for t, n in enumerate(ns):
    Dl = sp.symbols(f"D{t}_0:{n}"); al = sp.symbols(f"al{t}_0:{n}"); be = sp.symbols(f"be{t}_0:{n}"); syms += [Dl, al, be]
    x = [sp.Integer(0)]
    for i in range(n): x.append(x[-1] + Dl[i])
    pos.append(([*x], [x[i] + al[i] for i in range(n)], [x[i] + be[i] for i in range(n)]))
# rows (symbolic) — same construction as casc_pos.rows
P = net["P"]; e = lambda k: sp.Matrix([[1 if j == k else 0 for j in range(D)]])
z = {"E1": e(0)}
for j, p in enumerate(P): z[p] = e(0) - e(1 + j)
R = {"E1": z["E1"]}; R.update({p: z[p] for p in P}); zK = z["E1"]
for t in range(T):
    x, p, q = pos[t]; dl = zK - z[phos[t]]; u = e(1 + len(P) + t); K = net["kin"][t]
    for i, s in enumerate(net["X"][t]): R[s] = -zK + x[i] * dl + u
    for i in range(ns[t]):
        R[f"{K}:{net['X'][t][i]}"] = p[i] * dl + u; R[f"{phos[t]}:{net['X'][t][i + 1]}"] = q[i] * dl + u
    zK = R[net["X"][t][-1]]
enz = ["E1"] + P + [net["X"][t][-1] for t in range(T - 1)]
cs = {s: sp.Symbol("c_" + s.replace(":", "_")) for s in sp_ if s not in enz}
us = {E: sp.Symbol(f"u_{E}") for E in enz}
val = dict(cs)
for E in enz: val[E] = us[E] + W * sum((cs[s] for s in sp_ if s.split(":")[0] == E and ":" in s), sp.Integer(0))
M = sp.zeros(D, D)
for j, s in enumerate(sp_):
    M += val[s] * sp.Matrix(L[:, j].astype(int)).reshape(D, 1) * R[s]
Pd = sp.expand(sig * M.det(method="berkowitz"))
gens = list(cs.values()) + list(us.values())
poly = sp.Poly(Pd, *gens)
print(f"sizes {ns}: full expansion has {len(poly.terms())} monomials")
# universal side: map each monomial to a pattern instance
kind_of = {}
for t in range(T):
    K = net["kin"][t]
    for i, s in enumerate(net["X"][t]):
        if s in cs: kind_of[s] = ("X", t, i)
    for i in range(ns[t]):
        kind_of[f"{K}:{net['X'][t][i]}"] = ("KX", t, i); kind_of[f"{phos[t]}:{net['X'][t][i + 1]}"] = ("PX", t, i)
enzname = {"E1": "E1"}; enzname.update({p: p for p in P}); enzname.update({net["X"][t][-1]: f"K{t + 1}" for t in range(T - 1)})
Fd = {}
for m, c in F:
    Fd.setdefault(tuple(sorted((v[0], v[1]) if v[0] != "u" else v for v in m)), []).append((m, c))
inv = {v: k for k, v in cs.items()}; invu = {v: k for k, v in us.items()}
bad = 0; checked = 0
for mon, cf in poly.terms():
    items = []
    for g, e_ in zip(gens, mon):
        for _ in range(e_):
            items.append(("u", enzname[invu[g]]) if g in invu else kind_of[inv[g]])
    key = tuple(sorted((v[0], v[1]) if v[0] != "u" else v for v in items))
    # find the matching universal formula: try every candidate with a label assignment
    got = None
    for m, c in Fd.get(key, []):
        labs = sorted(set(v for v in m if v[0] != "u"), key=str)
        real = sorted(set(v for v in items if v[0] != "u"))
        if len(real) != len(labs): continue
        for perm in itertools.permutations(real):
            asg = dict(zip(labs, perm))
            if any((a[0], a[1]) != (b[0], b[1]) for a, b in asg.items()): continue
            if sorted(m.count(l) for l in labs) != sorted(items.count(asg[l]) for l in labs): continue
            if any(m.count(l) != items.count(asg[l]) for l in labs): continue
            sub = {}
            for sym in c.free_symbols - {W}:
                s = str(sym)
                if s[0] == "k": sub[sym] = pos[int(s[1:])][0][-1]; continue
                kind = {"x": "X", "p": "KX", "q": "PX"}[s[0]]; t, lab = map(int, s[1:].split("_"))
                v = asg[(kind, t, lab)]; sub[sym] = {"X": pos[t][0], "KX": pos[t][1], "PX": pos[t][2]}[kind][v[2]]
            got = sp.expand(c.subs(sub)); break
        if got is not None: break
    checked += 1
    if got is None or sp.expand(got - cf) != 0: bad += 1
print(f"   monomials checked {checked}, mismatches {bad}")
