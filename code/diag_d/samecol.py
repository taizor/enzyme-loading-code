# Inclusion per column: is a kind-(b) generator dead(c, s) (s a non-alternating hull vertex of the suffix similarities) in
# cone{dead(c, a0), dead(c, a1)} + slack (closed-form boxes of Lemma 117 and sign slacks)?  Same-column test, LP.
import sys, os
_a = sys.argv[:]
os.environ.update(CLOSED="1", BOX="1", COREKINDS="abcDT")
src = open("ksp_corecone.py").read().split("nz = np.abs(Gm).max(1) > 0")[0]
sys.argv = _a; exec(src)
import collections
from scipy.optimize import linprog
SL = np.array(slack); res = collections.Counter(); ex = []
segw = ns[j + 1:L]; a0, a1 = alt(segw, 0), alt(segw, 1)
for c in cols:
    if np.abs(c[:6]).max() == 0 or np.abs(c[6:]).max() > 0: continue
    Ca = np.array([[*v] for v in ()])
    def dead(c, G, V1, V2):
        v = np.zeros(9)
        for off in (0, 3):
            if np.abs(c[off:off + 3]).max() > 0: v[off:off + 3] = D.Dmap(G, V1, V2, c[off:off + 3])
        return v
    base = np.array([dead(c, *a0), dead(c, *a1)])
    for s in D.svert(segw):
        s = tuple(round(float(x), 6) for x in s)
        if s in (a0, a1): continue
        r = dead(c, *s)
        if np.abs(r).max() == 0: continue
        Cm = np.vstack([base, SL]); sc = np.abs(Cm).max(1); Cm = Cm / sc[:, None]; rr = r / np.abs(r).max()
        ok = linprog(np.zeros(len(Cm)), A_eq=Cm.T, b_eq=rr, bounds=(0, None), method="highs").status == 0
        ok0 = linprog(np.zeros(2), A_eq=(base / np.abs(base).max(1)[:, None]).T, b_eq=rr, bounds=(0, None), method="highs").status == 0
        res[(ok, ok0)] += 1
        if not ok and len(ex) < 3: ex.append((s, a0, a1, c[:6].round(3)))
print(f"n = {ns}, j = {j}: kind-(b) non-alternating vertices (per column): (in cone+slack, in cone without slack) -> {dict(res)}")
print("   examples outside:", ex)
# decompositions for a few cases: lambda on (a0, a1) and which slack vectors are used
if os.environ.get("SHOW"):
    names = []
    for i in pos: names.append(f"+e{i}")
    for i in neg: names.append(f"-e{i}")
    for (i, lead, bd) in ((1, 0, 'eps'), (2, 0, 'eta'), (3, 4, 'eps'), (5, 4, 'eta'), (6, 8, 'zeta'), (7, 8, 'zeta')): names += [f"e{i}+{bd}e{lead}", f"-e{i}+{bd}e{lead}"]
    k = 0
    for c in cols:
        if np.abs(c[:6]).max() == 0 or np.abs(c[6:]).max() > 0: continue
        base = np.array([dead(c, *a0), dead(c, *a1)])
        for s in D.svert(segw):
            s = tuple(round(float(x), 6) for x in s)
            if s in (a0, a1): continue
            r = dead(c, *s)
            if np.abs(r).max() == 0: continue
            Cm = np.vstack([base, SL]); w = np.ones(len(Cm)); w[:2] = 0
            sol = linprog(w, A_eq=Cm.T, b_eq=r, bounds=(0, None), method="highs")
            used = [(names[i - 2] if i >= 2 else ("a0", "a1")[i], round(x, 4)) for i, x in enumerate(sol.x) if x > 1e-9]
            print("  col", c[:6].round(2), "s", s, "a0", a0, "a1", a1, "->", used)
            k += 1
            if k >= 8: break
        if k >= 8: break
