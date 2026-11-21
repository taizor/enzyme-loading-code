# (B) via transport: l . D_S(x) / l_lead = x_lead + r1 x_1 + x_2 r2'  with  r2' = G r2 + V2 - V1 r1  (U block; K block mirrored).
# Over all words S, r2' runs in an interval I_{L-1} given by the 1-D recursion  I_t = hull_letters( g I_{t-1} + v2 - v1 R1 ),
# I_j = Lemma 140 box for r2.  Non-alternating words: I^na_t = hull( carriers(I^na_{t-1}), other letters(I_{t-1}) ), I^na_j = empty.
# Checks the kind-(b) columns (all words) and the U/K blocks of kind-(c) columns (non-alternating C0 words) at W = FAC W*.
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import numpy as np, ksp_risej_dec2 as D
A, B = D.A, D.B
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); L = len(ns) - 1; Wv = A.wstar(ns) * float(os.environ.get("FAC", "1"))
Xp = ns[0] + 1
for t in range(1, j): Xp = (ns[t] + 1) * Xp + (ns[t] if t % 2 else 0)
a = ns[j]; Xj = (a + 1) * Xp + (a if j % 2 else 0); sj = Xj - (1 if j % 2 else 0); dl = 2 * (a + 1) * Xp / (Wv + 1)
R2 = (-Xj * (1 + dl), sj * (1 + dl)); R1 = (-sj * (1 + dl) / (Wv + 1), Xj * (1 + dl) / (Wv + 1))       # U block: r2 = l2/l0, r1 = l1/l0
R5 = (-sj * (1 + dl), Xj * (1 + dl)); R3 = R1                                                         # K block: r5 = l5/l4, r3 = l3/l4
LETS = [(nm, g, a_, b_) for nm, g, a_, b_ in D.SH.LETS]
CAR = ("C0:10/00", "C0:10/01")
def step(I, n, Rr, mode, c0only, U=True):
    lo, hi = 9e300, -9e300
    for nm, g, aa, bb in LETS:
        if c0only and nm[:2] != "C0": continue
        if mode == "car" and nm not in CAR: continue
        if mode == "non" and nm in CAR: continue
        gg, v1, v2 = g(n), aa(n), bb(n)
        if U: base, w = v2, -v1          # r2' = g r + v2 - v1 r1
        else: base, w = -v1, v2          # r5' = g r - v1 + v2 r3
        cands = [gg * x + base + w * y for x in I for y in Rr]
        lo, hi = min(lo, *cands), max(hi, *cands)
    return (lo, hi)
def hullI(*Is):
    Is = [I for I in Is if I is not None]
    return (min(I[0] for I in Is), max(I[1] for I in Is)) if Is else None
res = {}
for U in (True, False):
    for c0only in (False, True):
        I = R2 if U else R5; Rr = R1 if U else R3; Ina = None
        for t in range(j + 1, L):
            n = ns[t]
            Ina_new = hullI(step(Ina, n, Rr, "car", c0only, U) if Ina else None, step(I, n, Rr, "non", c0only, U))
            I = step(I, n, Rr, "all", c0only, U); Ina = Ina_new
        res[(U, c0only)] = (I, Ina)
XL = Xp
for t in range(j, L): XL = (ns[t] + 1) * XL + (ns[t] if t % 2 else 0)
print(f"n = {ns}, j = {j}, W = {Wv:.1f}, X_(L-1) = {XL}")
for k, (I, Ina) in res.items(): print(f"   {'U' if k[0] else 'K'} block, {'C0 words' if k[1] else 'all words'}: I/X_(L-1) = [{I[0]/XL:.4f}, {I[1]/XL:.4f}]   non-alternating: [{Ina[0]/XL:.4f}, {Ina[1]/XL:.4f}]")
c = ns[L]; worst = {}
for ci, ents in enumerate(B.GEN2F):
    x = np.zeros(9)
    for jj, f in ents: x[jj] = f(c, Wv)
    kind = "b" if np.abs(x[6:]).max() == 0 else "c"
    if np.abs(x[:6]).max() == 0: continue
    for U in (True, False):
        xb = x[0:3] if U else x[3:6]
        if np.abs(xb).max() == 0: continue
        I, Ina = res[(U, kind == "c")]; J = (I if not os.environ.get("BNA") else res[(U, False)][1]) if kind == "b" else Ina; Rr = R1 if U else R3
        if U: lead, oth, x2 = xb[0], xb[1], xb[2]
        else: lead, oth, x2 = xb[1], xb[0], xb[2]
        val = lead + min(r * oth for r in Rr) + min(x2 * J[0], x2 * J[1])
        key = (kind, "U" if U else "K"); worst[key] = min(worst.get(key, 9), val / lead)
print("   min (value / lead) over columns:", {k: round(v, 4) for k, v in worst.items()})
# ---- kinds d and e by transport ----
th = {L - 1: (ns[L] + 1) / (Wv - ns[L] + 1)}
for t in range(L - 1, j, -1): th[t - 1] = (th[t] + ns[t]) / (Wv - ns[t] + 1)
rmin = {t: np.prod([Wv - q + 1 for q in ns[t + 1:L]]) for t in range(j, L)}
def trans(I, seg_ns, Rr, U, c0only=False, only=None):
    for k_, n in enumerate(seg_ns):
        if only is not None and k_ == 0:
            nm, g, aa, bb = only; gg, v1, v2 = g(n), aa(n), bb(n)
            base, w = (v2, -v1) if U else (-v1, v2)
            cands = [gg * x + base + w * y for x in I for y in Rr]; I = (min(cands), max(cands)); continue
        I = step(I, n, Rr, "all", c0only, U)
    return I
wd = {}
for ci, ents in enumerate(B.GEN2F):
    x = np.zeros(9)
    for jj, f in ents: x[jj] = f(c, Wv)
    if np.abs(x[:6]).max() == 0 or np.abs(x[6:]).max() == 0: continue
    for s in range(j + 1, L):
        for let in LETS:
            nm, g, aa, bb = let
            if nm[:2] == "C0": continue
            n = ns[s]; gg, av_, bv_ = g(n), aa(n), bb(n)
            for U in (True, False):
                xb = x[0:3] if U else x[3:6]; Rr = R1 if U else R3; I0 = R2 if U else R5
                Is1 = trans(I0, ns[j + 1:s], Rr, U)                                  # through S1 (all words)
                Ifull = trans(Is1, ns[s:L], Rr, U, c0only=True, only=let)          # letter, then C0 words on S2
                ex = [np.zeros(3)]
                if nm[:2] in ("FC", "C1") and ((nm[:2] == "FC") == U):
                    ex = []
                    for s1_ in (1, -1):
                        for s2_ in (1, -1):
                            z1, z2 = s1_ * th[s], s2_ * th[s]; r0 = rmin[s] * x[8]
                            ex.append(r0 * (np.array([z1 + bv_ + Wv, z2 - av_, gg]) if U else np.array([-z1 - bv_, -z2 + av_ + Wv, -gg])))
                for e in ex:
                    if U: lead, oth, x2 = xb[0] + e[0], xb[1] + e[1], xb[2]; e2 = e[2]
                    else: lead, oth, x2 = xb[1] + e[1], xb[0] + e[0], xb[2]; e2 = e[2]
                    if abs(lead) + abs(oth) + abs(x2) + abs(e2) == 0: continue
                    val = lead + min(r * oth for r in Rr) + min(x2 * Ifull[0], x2 * Ifull[1]) + min(e2 * Is1[0], e2 * Is1[1])
                    key = ("d", "U" if U else "K"); wd[key] = min(wd.get(key, 9), val / max(abs(lead), 1e-300))
for s in range(j + 1, L):
    for nm, g, aa, bb in LETS:
        if nm[:2] not in ("FC", "C1"): continue
        n = ns[s]; gg, av_, bv_ = g(n), aa(n), bb(n); U = nm[:2] == "FC"; Rr = R1 if U else R3
        Is1 = trans(R2 if U else R5, ns[j + 1:s], Rr, U)
        for s1_ in (1, -1):
            for s2_ in (1, -1):
                z1, z2 = s1_ * th[s], s2_ * th[s]
                w = (z1 + bv_ + Wv, z2 - av_, gg) if U else (-z1 - bv_, -z2 + av_ + Wv, -gg)
                lead, oth, x2 = (w[0], w[1], w[2]) if U else (w[1], w[0], w[2])
                val = lead + min(r * oth for r in Rr) + min(x2 * Is1[0], x2 * Is1[1])
                key = ("e", "U" if U else "K"); wd[key] = min(wd.get(key, 9), val / lead)
print("   kinds d, e by transport, min (value / lead):", {k: round(float(v), 4) for k, v in wd.items()})
