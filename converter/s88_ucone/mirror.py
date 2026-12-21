"""Phase 20: the mirror involution of the U parts: class u -> the class whose U part is (s_f, s_2, s_1).
Reads ucone.json (U parts), writes swap.json {u: sigma(u)} and coneN_rep.json (the triangle data of coneN.json
restricted to one class of each pair, the smaller index).  The Lean side checks every pair (EL.UMirror.mirOK)."""
import json, sympy as sp
U = json.load(open('ucone.json'))['U']
key = lambda t: tuple(sp.srepr(sp.expand(sp.sympify(x))) for x in t)
idx = {}
for i, u in enumerate(U): idx.setdefault(key(u), i)
sw = {i: idx[key([u[0], u[2], u[1]])] for i, u in enumerate(U)}
assert all(sw[sw[i]] == i for i in sw)
json.dump({str(k): v for k, v in sw.items()}, open('swap.json', 'w'))
c = json.load(open('coneN.json'))['cone']
json.dump({'cone': {k: v for k, v in c.items() if int(k) <= sw[int(k)]}}, open('coneN_rep.json', 'w'))
print(len(sw), sum(1 for i in sw if sw[i] == i))
