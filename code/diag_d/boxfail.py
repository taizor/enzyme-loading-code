# For the non-core generators outside the box cone alone: which block / condition fails?  (block U: lead 0, K: lead 4, P: lead 8)
import sys, os
_a = sys.argv[:]
os.environ.update(CLOSED="1", BOX="1", COREKINDS="abcDT")
src = open("ksp_corecone.py").read().split("nz = np.abs(Gm).max(1) > 0")[0]
sys.argv = _a; exec(src)
import collections
nz = np.abs(Gm).max(1) > 0
Xv = ns[0] + 1
for t in range(1, j): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
Pi = int(np.prod([v + 1 for v in ns[:j]])); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
Sx = (ns[j] + 1) * Xv + ns[j]; eta = 1.5 * Sx; eps = 1.5 * (TH + Sx / (Wv + 1)); zeta = 1.5 / (Wv + 1)
BD = {0: [(1, eps), (2, eta)], 4: [(3, eps), (5, eta)], 8: [(6, zeta), (7, zeta)]}
print("sign slack coords: pos", pos, "neg", neg)
st = collections.Counter(); ex = []
for i in np.where(~core & nz)[0]:
    g = Gm[i]; fails = []
    for lead, lst in BD.items():
        need = sum(bd * abs(g[k]) for k, bd in lst if k not in pos and k not in neg) + sum(bd * max(0, -g[k]) for k, bd in lst if k in pos) + sum(bd * max(0, g[k]) for k, bd in lst if k in neg)
        slackL = g[lead] - need
        if lead in pos: ok = slackL >= -1e-9 * max(1, abs(g).max())
        elif lead in neg: ok = False if need > 0 else True
        else: ok = abs(g[lead]) < 1e-12 and need < 1e-12
        if not ok: fails.append((lead, round(float(g[lead]), 3), round(float(need), 3)))
    for k in range(9):
        if all(k != lead and k not in [x for x, _ in BD[lead]] for lead in BD): pass
    lb = lab[i]; key = (lb if lb == 'a' else lb[0]) + ("" if not fails else " fail@" + ",".join(str(f[0]) for f in fails))
    st[key] += 1
    if fails and len(ex) < 6: ex.append((lb, [round(float(x), 3) for x in g], fails))
print(dict(st))
for e in ex: print("  ", str(e).replace("np.float64", "")[:400])
