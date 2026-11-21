"""(B) for kind (b): the block inequality with the boxes of Lemma 140 at the vertices of Q(P - m) (Lemma 141), m in {4, P''}
(endpoints suffice: the vertex is affine in m and the condition is concave).  Suffix of >= 3 tiers (parametrization of ksp_core_d1b.py:
n1 = n_{j+1}, P'' = 4 + 2E + F, P = (n1+1) P''), prefix X' = (n0+1)Pi0 + S0.  Exact coefficient tests (flint), domain cascade.
For each column (U and/or K part, no P part), vertex, block and the 4 sign choices (s1, s2):
   (W+1)^2 lead + (W+1) D1 t2 + D1 t1 >= 0,  D1 = W + 1 + 2(a+1)X'  ((1 + delta)(W+1)),
   coordinate 2 / 5 (scale X_j): s=+: -X_j g (coord 2), -s_j g (coord 5);  s=-: +s_j g (coord 2), +X_j g (coord 5)
   coordinate 1 / 3 (scale X_j/(W+1)): s=+: -s_j g;  s=-: +X_j g.
Usage: JPAR=odd|even TPAR=odd|even ksp_boxB.py"""
import sys, os
_a = sys.argv[:]
sys.argv = ["ksp_core_d1b.py", "gen", "0", "1"]
os.environ.setdefault("D4", "1")
src = open("ksp_core_d1b.py").read().split("def parts(e):")[0]
DOMS = os.environ.get("DOMS", "Bj,Bj1x,K3odd,K3even,Blast,B0x").split(",")
sys.argv = ["x", "1,1", "1"]
import ksp_risej_dec2 as Dm
B = Dm.B
results = {}; PROBES = {}
G0 = {}
for dn in DOMS:
    if dn == "K3odd" and os.environ.get("TPAR") != "odd": continue
    if dn == "K3even" and os.environ.get("TPAR") != "even": continue
    g = {}; os.environ["DOM"] = dn; sys.argv = ["ksp_core_d1b.py", "gen", "0", "1"]; exec(src, g)
    av, cv, Wd, XP, P, PPP, jo = g["av"], g["cv"], g["Wd"], g["XP"], g["P"], g["PPP"], g["jo"]
    pos = lambda q: q.is_zero() or min(q.coeffs()) >= 0
    W1 = Wd + 1; Xj = (av + 1) * XP + jo * av; sj = Xj - jo; D1 = W1 + 2 * (av + 1) * XP
    ok_here = {}
    for ci, ents in enumerate(B.GEN2F):
        col = [0] * 9
        for jj, f in ents: col[jj] = f(cv, Wd)
        if any(not (isinstance(x, int) and x == 0) for x in col[6:]): continue
        for mval in ("4", "P''"):
            m = 4 + 0 * PPP if mval == "4" else PPP
            R = P - m; S = 2 * P - 1 - R; T2 = 2 * P - 1
            verts = []
            for s in (1, -1):
                for t in (1, -1): verts += [(s * R, t * S, 0), (s * R, 0, t * S)]
                verts += [(0, s * T2, 0), (0, 0, s * T2)]
            for vi, (G, V1, V2) in enumerate(verts):
                okall = True
                for off in (0, 3):
                    x = col[off:off + 3]
                    if all(isinstance(e, int) and e == 0 for e in x): continue
                    lead = x[0] + x[2] * V2 if off == 0 else x[1] - x[2] * V1
                    if off == 0: gA, gB = x[1] - x[2] * V1, G * x[2]          # coord 1, coord 2
                    else: gA, gB = x[0] + x[2] * V2, G * x[2]                   # coord 3, coord 5
                    for s1 in (1, -1):
                        for s2 in (1, -1):
                            tA = (-sj * gA) if s1 == 1 else (Xj * gA)
                            if off == 0: tB = (-Xj * gB) if s2 == 1 else (sj * gB)
                            else: tB = (-sj * gB) if s2 == 1 else (Xj * gB)
                            e = W1 * W1 * lead + W1 * D1 * tB + D1 * tA
                            if not pos(e):
                                okall = False
                                if os.environ.get('PROBE'):
                                    import random; random.seed(1); nv = len(e.context().gens()); mn = None
                                    for _ in range(300):
                                        pt = [random.choice([0, 0, 1, 2, 5, 20, 100]) for _ in range(nv)]
                                        val = int(e(*pt)); mn = val if mn is None else min(mn, val)
                                    PROBES.setdefault((dn, ci, mval, vi), []).append(mn)
                ok_here[(ci, mval, vi)] = okall
    results[dn] = ok_here
    print(dn, ":", sum(ok_here.values()), "of", len(ok_here), "cases pass", flush=True)
keys = next(iter(results.values())).keys()
bad = [k for k in keys if not any(r.get(k) for r in results.values())]
if os.environ.get("PROBE"):
    for k in bad[:6]:
        print("  probe", k, {d: min(v) for (d, *kk), v in PROBES.items() if tuple(kk) == k})
print(f"JPAR {os.environ.get('JPAR')} TPAR {os.environ.get('TPAR')}: kind (b) at Q vertices: {len(keys)} cases, failing on every domain: {len(bad)}; first {bad[:8]}")
