"""Threshold of the PURE LEVEL-1 class of connected words: single-variable first and middle letters, a three-variable last
letter (level-1 column, Lemma 79 generators).  Uses Lemmas 74, 76, 77:
  alive at L-1 (last non-carrier = entry E at tier s >= 1, then carriers):  value = (1, y) E_{U->.} r,  y in H_{s-1}
      -> a0 + a.y, minimum a0 - h_{s-1}(-a)    (r = carrier word x column, enumerated; h by the recursion of Lemma 77)
  entry on tier 0 (first letter C0 or FC), then carriers: value = v_0 . r, enumerated
  dead at L-1: the last non-carrier letter is X (tier s >= 1, same formula as an entry, or X on tier 0): exact.
  (A first version used the superset y in H_{L-1} for the dead slice; that gave thresholds ABOVE W*, e.g. T = 5,
  n = (1,2,3,2,3): 345.15 vs W* 338.87 -- an artefact of the superset.)
Threshold = smallest W above which all values >= 0 (bisection, float), compared with W* (forms of Conjecture 64).
Usage: ksp_l1class.py T nsizes [nmax] [seed]"""
import sys, os, pickle, random, itertools, numpy as np, sympy as sp
import ksp_tletters as TL
from ksp_rule import all_forms
T = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
L = T - 1; W, n = sp.symbols("W n"); LET = pickle.load(open("ksp_vletters.pkl", "rb"))
L1 = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0), (1,0,0,0,0,1), (1,0,0,1,0,0), (1,0,0,0,1,0), (0,1,0,0,0,1), (0,1,0,1,0,0), (0,1,0,0,1,0)]
def lam(Lt, rows, cols):
    return [(rows.index(si), cols.index(so), sp.lambdify((n, W), e, "math")) for (si, so), e in Lt.items() if si in rows and so in cols]
MID = {"C0": [], "C1": [], "FC": [], "X": []}
for Lt, (vb, ch) in LET["mid"]:
    if len(vb) == 1: MID[vb[0][0]].append(lam(Lt, L1, L1))
FIRST = {"C0": [], "FC": [], "X": []}
for Lt, (vb, ch) in LET["first"]:
    if len(vb) == 1 and vb[0][0] in FIRST: FIRST[vb[0][0]].append(lam(Lt, [TL.INIT], L1))
GEN = [c for _, c in pickle.load(open("ksp_lastcone_1.pkl", "rb"))["gen"]]
ST1 = [st for st in TL.STATES if st[0] + st[1] + st[2] == 1]     # index order used by ksp_lastcone.py
GENF = [[(L1.index(ST1[j]), sp.lambdify((n, W), e, "math")) for j, e in c.items()] for c in GEN]
U_ = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0)]
START = []
for Lt, (vb, ch) in LET["first"]:
    if len(vb) == 1 and (TL.INIT, U_[0]) in Lt:
        START.append((sp.lambdify(n, Lt.get((TL.INIT, U_[1]), 0), "math"), sp.lambdify(n, Lt.get((TL.INIT, U_[2]), 0), "math")))
def mat(ents, nv, Wv, r=9, c=9):
    M = np.zeros((r, c))
    for i, j, f in ents: M[i, j] = f(nv, Wv)
    return M
def h_pair(t, ns, U):
    """(h_t(U), h_t(-U)) for an array of directions U (k x 2), Lemma 77."""
    if t == 0:
        P = np.array([[f1(ns[0]), f2(ns[0])] for f1, f2 in START])
        return (U @ P.T).max(axis=1), (-U @ P.T).max(axis=1)
    a, b = h_pair(t - 1, ns, U); m = ns[t]
    def term(hp, hm, V):
        c1 = m * hp + np.maximum((m + (V[:, 0] > 0)) * V[:, 0], (m + (V[:, 1] > 0)) * V[:, 1])
        c2 = (m + 1) * hm - m * np.minimum(V[:, 0], V[:, 1])
        return np.maximum(c1, c2)
    return term(a, b, U), term(b, a, -U)
def min_value(ns, Wv):
    cols = np.array([[0.0] * 9 for _ in GENF])
    for k, ents in enumerate(GENF):
        for j, f in ents: cols[k, j] = f(ns[L], Wv)
    worst = np.inf
    # right vectors: carriers on tiers s+1..L-1 applied to the columns
    R = {L - 1: cols}
    for t in range(L - 1, 0, -1):
        Cs = [mat(e, ns[t], Wv) for e in MID["C0"]]
        R[t - 1] = np.vstack([(C @ R[t].T).T for C in Cs])
    # entries on middle tiers s = 1..L-1
    for s in range(1, L):
        Rs = R[s]
        for kind in ("C1", "FC", "X"):           # X = last killer: the dead slice, exactly
            for e in MID[kind]:
                E = mat(e, ns[s], Wv)[:3]          # rows f, e1, e2 (U row of the input)
                A = Rs @ E.T                       # columns: coefficient of f, e1, e2
                a0 = A[:, 0]; a = A[:, 1:3]
                hm, _ = h_pair(s - 1, ns, -a)      # h_{s-1}(-a)
                worst = min(worst, (a0 - hm).min())
    # entry on tier 0
    for kind in ("C0", "FC", "X"):
        for e in FIRST[kind]:
            v = mat(e, ns[0], Wv, 1, 9)[0]
            worst = min(worst, (R[0] @ v).min())
    return worst
def wstar(ns):
    r = []
    for b, d in all_forms([sp.Integer(x) for x in ns]):
        b, d = float(b), float(d); p, q = 2 - b, 1 - 2 * b + d; r.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return max(r)
if __name__ == "__main__":
    random.seed(SEED)
    for _ in range(NSZ):
        ns = ([int(x) for x in os.environ['SIZES'].split(',')] if os.environ.get('SIZES') else [random.randint(1, NMAX) for _ in range(T)]); Ws = wstar(ns)
        if os.environ.get('WABS'):
            Wl = [float(x) for x in os.environ['WABS'].split(',')]
            okw = all(min_value(ns, Wq) >= -1e-12 * Wq ** 3 for Wq in Wl)
            print(f"WABS check, n = {ns}: all words >= 0 at W in {Wl}: {okw}", flush=True); continue
        lo, hi = 1.0, 4 * Ws
        if min_value(ns, hi) < -1e-9 * hi ** 3: print(ns, "negative even at 4 W*"); continue
        for _ in range(50):
            m = (lo + hi) / 2
            if min_value(ns, m) >= -1e-9 * m ** 3: hi = m
            else: lo = m
        print(f"T = {T}, n = {ns}: level-1 class threshold {hi:.6f}, W* = {Ws:.6f}, ratio {hi / Ws:.6f}", flush=True)
