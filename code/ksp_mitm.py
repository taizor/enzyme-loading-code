"""Connected words of an interval path by MEET IN THE MIDDLE (no cone pruning; exact-duplicate removal only).
Type 'closed': tier 0 is a first tier (start INIT).  Type 'open': entered at the level-0 state (tier 0 = middle tier with
a two- or three-variable letter).  Forward enumeration of level-1 / level-2 left vectors up to cut c, backward enumeration
of right vectors (Lemma 79 generators at the last tier), generator letters only (Lemma 70), then all pairs.
Each value v.r is divided by its cancellation scale |v|.|r|: 'negative' means ratio < -TOLR = -1e-9.
Usage: ksp_mitm.py closed|open n0,n1,...  [W-multipliers of the interval's own W*, default sharp test]"""
import sys, os, time, pickle, numpy as np
_argv = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
sys.argv = _argv
LET = A.LET; GM = B.GM; GF = set(pickle.load(open("ksp_tgens_first.pkl", "rb"))); TOLR = 1e-9; DIG = int(os.environ.get('DIG', '17'))
Z = [(0, 0, 0, 0, 0, 0)]
MID11 = [A.lam(Lt, A.L1, A.L1) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 1 and k in GM]
EMPTY = [A.lam(Lt, B.L2, A.L1) for Lt, (vb, ch) in LET["mid"] if len(vb) == 0]
START = {"closed": ([A.lam(Lt, [TL.INIT], A.L1) for k, (Lt, (vb, ch)) in enumerate(LET["first"]) if len(vb) == 1 and k in GF],
                    [A.lam(Lt, [TL.INIT], B.L2) for k, (Lt, (vb, ch)) in enumerate(LET["first"]) if len(vb) == 2 and k in GF]),
         "open": ([A.lam(Lt, Z, A.L1) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 2 and k in GM],
                  [A.lam(Lt, Z, B.L2) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 3 and k in GM])}
def wclosed(ns):
    if len(ns) == 2:
        n0, n1 = ns; a = n1 * (n0 + 2) - 1; b = n0 * (n1 + 2) - 2; c = 2 * n0 * (n1 + 1) - 1
        return max(a, (b + (b * b + 4 * c) ** 0.5) / 2)
    return A.wstar(ns)
def norm(R):
    """remove zero rows and duplicates.  Duplicates are detected after COLUMN EQUILIBRATION (each coordinate divided by its
    largest modulus in the set) and row normalisation.  Default DIG = 17: only BITWISE-EQUAL rows are merged.  (Rounding to
    13 digits lost the critical word at T = 6, n = (1,1,1,40,20,40), W* = 3.8e5.)  The coordinates differ by powers of W,
    and a plain 11-digit rounding merged distinct vectors and LOST the critical word at T = 7, n = (2,3,4,1,1,5,2)."""
    R = R[np.abs(R).max(axis=1) > 0]; R = R / np.abs(R).max(axis=1)[:, None]
    cm = np.abs(R).max(axis=0); cm[cm == 0] = 1.0
    X = R / cm[None, :]; X = X / np.abs(X).max(axis=1)[:, None]
    _, idx = np.unique(X if DIG >= 17 else np.round(X, DIG), axis=0, return_index=True); return R[idx]
def bk(ents, nv, Wv, R): return [(A.mat(e, nv, Wv) @ R.T).T for e in ents] if len(R) else []
def fw(ents, nv, Wv, V): return [V @ A.mat(e, nv, Wv) for e in ents] if len(V) else []
def stack(parts): return norm(np.vstack(parts)) if parts else np.zeros((0, 9))
def min_value(typ, ns, Wv, info=None):
    m = len(ns); L = m - 1; c = min(L - 1, L // 2)                    # left: tiers 0..c, right: tiers c+1..L
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, f in ents: c1[k, j] = f(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    R1, R2 = norm(c1), norm(c2)
    for t in range(L - 1, c, -1):
        R1, R2 = stack(bk(MID11, ns[t], Wv, R1) + bk(B.MID12, ns[t], Wv, R2)), stack(bk(B.MID22, ns[t], Wv, R2) + bk(EMPTY, ns[t], Wv, R1))
    s1, s2 = START[typ]
    V1 = stack([A.mat(e, ns[0], Wv, 1, 9) for e in s1]); V2 = stack([A.mat(e, ns[0], Wv, 1, 9) for e in s2])
    for t in range(1, c + 1):
        V1, V2 = stack(fw(MID11, ns[t], Wv, V1) + fw(EMPTY, ns[t], Wv, V2)), stack(fw(B.MID22, ns[t], Wv, V2) + fw(B.MID12, ns[t], Wv, V1))
    worst = np.inf
    for V, R in ((V1, R1), (V2, R2)):
        if not len(V) or not len(R): continue
        RT = np.ascontiguousarray(R.T); step = max(1, int(2e7 // max(1, len(R))))
        RA = np.abs(RT)
        for i in range(0, len(V), step):                           # value relative to its cancellation scale |v|.|r|
            P = V[i:i + step] @ RT; Q = np.abs(V[i:i + step]) @ RA; Q[Q == 0] = 1.0
            worst = min(worst, (P / Q).min())
    if info is not None: info.append((len(V1), len(V2), len(R1), len(R2)))
    return worst
if __name__ == "__main__":
    typ = sys.argv[1]; ns = [int(x) for x in sys.argv[2].split(",")]; Ws = wclosed(ns); t0 = time.time(); info = []
    if len(sys.argv) > 3:
        ms = [float(x) for x in sys.argv[3].split(",")]; vals = [min_value(typ, ns, Ws * f, info) for f in ms]
        print(f"{typ} n = {ns}, W* = {Ws:.6f}: min normalised value at W*x{ms}: {['%.2e' % v for v in vals]}; ALL >= 0: {all(v >= -TOLR for v in vals)} "
              f"(sizes {info[0]}, {time.time()-t0:.0f}s)", flush=True)
    else:
        hi = min_value(typ, ns, Ws * (1 + 1e-5), info); lo = min_value(typ, ns, Ws * (1 - 1e-5))
        print(f"{typ} n = {ns}, W* = {Ws:.6f}: min at W*(1+1e-5) = {hi:.2e} (>= 0: {hi >= -TOLR}); min at W*(1-1e-5) = {lo:.2e} (< 0: {lo < -TOLR}); "
              f"sizes V1,V2,R1,R2 {info[0]} ({time.time()-t0:.0f}s)", flush=True)
