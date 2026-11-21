"""Idea (c): are the generators of Lemma 112 in the cone of the 'core' generators (every similarity factor an alternating
carrier word) plus slack directions e_i (coordinates i on which every level-2 left vector l = p R_j is >= 0)?  LP test.
Usage: ksp_corecone.py n0,..,nL j [fac]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import numpy as np, collections
from scipy.optimize import linprog
import ksp_risej_dec2 as D
A, B = D.A, D.B
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); fac = float(_a[3]) if len(_a) > 3 else 1.0
L = len(ns) - 1; Wv = fac * A.wstar(ns)
def alt(seg, first):
    G, V = 1.0, np.zeros(2)
    for t, n in enumerate(seg):
        v = np.array([0.0, -n]) if (t + first) % 2 == 0 else np.array([-n, 0.0]); G, V = -(n + 1) * G, -(n + 1) * V + v
    return (round(G, 6), round(V[0], 6), round(V[1], 6))
import os; DEF = int(os.environ.get("DEFECT", "0"))
_cache = {}
def words(seg):
    seg = tuple(seg)
    if seg in _cache: return _cache[seg]
    out = {alt(seg, 0), alt(seg, 1)}
    if DEF:
        for s in range(len(seg)):
            for name, g, a, b in D.SH.LETS:
                gg, aa, bb = g(seg[s]), a(seg[s]), b(seg[s])
                for f1 in (0, 1):
                    for f2 in (0, 1):
                        G, V = 1.0, np.zeros(2)
                        for t, n in enumerate(seg):
                            if t == s: G, V = gg * G, gg * V + np.array([aa, bb]); continue
                            f = f1 if t < s else f2
                            v = np.array([0.0, -n]) if (t + f) % 2 == 0 else np.array([-n, 0.0]); G, V = -(n + 1) * G, -(n + 1) * V + v
                        out.add((round(G, 6), round(V[0], 6), round(V[1], 6)))
    _cache[seg] = out; return out
def isalt(seg, gv): return len(seg) == 0 or tuple(round(float(x), 6) + 0.0 for x in gv) in words(seg)
cols = np.zeros((len(B.GEN2F), 9))
for c, ents in enumerate(B.GEN2F):
    for jj, f in ents: cols[c, jj] = f(ns[L], Wv)
D.RAW = True; Gm = D.chat(ns, Wv, j, cols); lab = list(D.LAB)
core = np.zeros(len(Gm), bool)
for i, lb in enumerate(lab):
    if lb == 'a': core[i] = True
    elif lb[0] in ('b', 'c'): core[i] = isalt(ns[j + 1:L], lb[1:4])
    elif lb[0] == 'd': core[i] = isalt(ns[lb[1] + 1:L], lb[3]) and isalt(ns[j + 1:lb[1]], lb[4])
    elif lb[0] == 'e': core[i] = isalt(ns[j + 1:lb[1]], lb[3])
CK = os.environ.get("COREKINDS", "abcde")
for i, lb in enumerate(lab):
    if core[i] and (lb if lb == 'a' else lb[0]) not in CK and not ('D' in CK and lb[0] == 'd' and lb[1] == j + 1) and not ('T' in CK and lb[0] == 'd' and lb[1] == L - 1): core[i] = False
DLET = os.environ.get("DLET")
if DLET:
    for i, lb in enumerate(lab):
        if core[i] and lb[0] == 'd' and lb[2][:2] not in DLET.split(',') and lb[2] not in DLET.split(','): core[i] = False
V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in D.FIRST])
for t in range(1, j):
    V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in D.MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
Lft = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in B.FIRST2]) if j == 0 else np.vstack([V @ A.mat(e, ns[j], Wv) for e in B.MID12])
pos = [i for i in range(9) if (Lft[:, i] >= 0).all()]; neg = [i for i in range(9) if (Lft[:, i] <= 0).all()]
slack = [np.eye(9)[i] for i in pos] + [-np.eye(9)[i] for i in neg]
BOX = int(os.environ.get("BOX", "0")); boxinfo = []
if BOX and os.environ.get("CONJBOX") and j >= 1:     # conjectured sharp sided box: X = X_j, d = TH (Lemma 117), big side by the parity of j
    Xv = ns[0] + 1
    for t in range(1, j + 1): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
    Pi = int(np.prod([v + 1 for v in ns[:j]])); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
    Pj = int(np.prod([v + 1 for v in ns[:j + 1]])); dl = float(os.environ.get("DSCALE", "1")) * Pj / (Wv + 1); big, sml = Xv * (1 + dl), (Xv - (1 if j % 2 == 1 else 0)) * (1 + dl)
    R = {2: (-big, sml), 1: (-sml / (Wv + 1), big / (Wv + 1)), 3: (-sml / (Wv + 1), big / (Wv + 1)), 5: (-sml, big),
         6: (-dl / (Wv + 1), (1 + dl) / (Wv + 1)), 7: (-(1 + dl) / (Wv + 1), dl / (Wv + 1))}
    LEAD = {1: 0, 2: 0, 3: 4, 5: 4, 6: 8, 7: 8}
    for i, (lo, hi) in R.items():
        v = np.zeros(9); v[i] = 1; v[LEAD[i]] = -lo; slack.append(v.copy()); v = np.zeros(9); v[i] = -1; v[LEAD[i]] = hi; slack.append(v)
    print("   conjectured sided box:", {i: (round(a, 5), round(b, 5)) for i, (a, b) in R.items()}, "TH", round(TH, 4))
    BOX = 0
if BOX and os.environ.get("CLOSED") and j >= 1:
    Xv = ns[0] + 1
    for t in range(1, j): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
    Pi = int(np.prod([v + 1 for v in ns[:j]])); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
    Sx = (ns[j] + 1) * Xv + ns[j]; eta = 1.5 * Sx; eps = 1.5 * (TH + Sx / (Wv + 1)); zeta = 1.5 / (Wv + 1)
    for (i, lead, bd) in ((1, 0, eps), (2, 0, eta), (3, 4, eps), (5, 4, eta), (6, 8, zeta), (7, 8, zeta)):
        v = np.zeros(9); v[i] = 1; v[lead] = bd; slack.append(v.copy()); v = np.zeros(9); v[i] = -1; v[lead] = bd; slack.append(v)
    print(f"   closed-form box of Lemma 117: eps {eps:.4f}, eta {eta:.3f}, zeta {zeta:.5f} (X = {Xv}, TH = {TH:.4f})")
elif BOX:
    for off, lead in ((0, 0), (3, 4), (6, 8)):
        rows = Lft[np.abs(Lft[:, off:off + 3]).max(1) > 0]; ld = rows[:, lead]
        if (ld <= 0).any(): boxinfo.append((off, "lead not > 0 on some rows")); continue
        for i in range(off, off + 3):
            if i == lead: continue
            q = rows[:, i] / ld; lo, hi = q.min(), q.max(); BS = float(os.environ.get("BOXSCALE", "1")); lo, hi = min(lo * BS, -abs(hi) * (BS - 1)), max(hi * BS, abs(lo) * (BS - 1)); boxinfo.append((i, lead, float(lo), float(hi)))
            v = np.zeros(9); v[i] = 1; v[lead] = -lo; slack.append(v.copy()); v = np.zeros(9); v[i] = -1; v[lead] = hi; slack.append(v)
    print("   boxes (coordinate, lead, min ratio, max ratio):", [(a, b, round(c, 4), round(d, 4)) if len(t) == 4 else t for t in boxinfo for (a, b, c, d) in [t if len(t) == 4 else (0, 0, 0, 0)]])
nz = np.abs(Gm).max(1) > 0; Gn = Gm / np.where(nz, np.abs(Gm).max(1), 1)[:, None]
C = np.vstack(([] if os.environ.get("NOCORE") else [np.unique(Gn[core & nz], axis=0)]) + [np.array(slack)])
print(f"n = {ns}, j = {j}, W = {fac} W*: {int(nz.sum())} generators, core {int((core & nz).sum())} ({len(C) - len(slack)} distinct); left coordinates always >= 0: {pos}, always <= 0: {neg}", flush=True)
selD = np.array([lb != 'a' and lb[0] == 'd' and lb[1] in (j + 1, L - 1) for lb in lab]) if os.environ.get('ONLYD') else np.ones(len(lab), bool)
rest = np.unique(Gn[~core & nz & selD], axis=0); st = collections.Counter(); S = np.ones(9)
NS_ = int(os.environ.get("SAMPLE", "0"))
if NS_ and len(rest) > NS_: rest = rest[np.random.RandomState(1).choice(len(rest), NS_, replace=False)]
for r in rest:
    ok = False
    for sc in (1.0, 1e3, 1e6):          # rescale the dead coordinates against LP tolerance
        S[:6] = sc; C2 = C * S; C2 = C2 / np.abs(C2).max(1)[:, None]; r2 = r * S; r2 = r2 / np.abs(r2).max()
        if linprog(np.zeros(len(C2)), A_eq=C2.T, b_eq=r2, bounds=(0, None), method="highs").status == 0: ok = True; break
    st[ok] += 1
print(f"   other generators (distinct {len(rest)}): in the core cone + slack: {st[True]}, outside: {st[False]}")
# which generators are outside?  (labels)
out = collections.Counter(); ex = []
Gk = {tuple(np.round(g, 12)): lb for g, lb in zip(Gn, lab)}
for r in rest:
    S[:6] = 1e3; C2 = C * S; C2 = C2 / np.abs(C2).max(1)[:, None]; r2 = r * S; r2 = r2 / np.abs(r2).max()
    if linprog(np.zeros(len(C2)), A_eq=C2.T, b_eq=r2, bounds=(0, None), method="highs").status != 0:
        lb = Gk.get(tuple(np.round(r, 12)), ("?",)); out[(lb[0],) + ((lb[1], lb[2] if os.environ.get('FULLNAME') else lb[2][:2]) if lb[0] in ("d", "e") else ())] += 1
        if len(ex) < 6: ex.append(lb)
print("   outside by kind:", dict(out)); print("   examples:", str(ex).replace("np.float64", "")[:900])
