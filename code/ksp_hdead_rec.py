"""Dead support h^D_t in MIXED directions: test of the three-term recursion
   h^D_t(u) = max( n h_{t-1}(u) + n u+,   n h_{t-1}(-u) + n u-,   (n+1) h^D_{t-1}(-u) + n u- ),      u+ = max(u1, u2), u- = max(-u1, -u2),
   h^D_0(u) = n_0 (u+ + u-),
against the full recursion over the 7 X maps and the 7 C0 maps (ksp_hdead.hD).  Also the gap h - h^D.
Usage: ksp_hdead_rec.py nsizes [seed]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "1"]
import numpy as np, random, collections
import ksp_hdead as H
A = H.A
def rec(t, ns, U):
    up = np.maximum(U.max(1), 0); um = np.maximum((-U).max(1), 0)
    if t == 0: v = ns[0] * (up + um); return v, v.copy()
    hp, hm = A.h_pair(t - 1, ns, U); dp, dm = rec(t - 1, ns, U); n = ns[t]
    P = np.stack([n * hp + n * up, n * hm + n * um, (n + 1) * dm + n * um]); M = np.stack([n * hm + n * um, n * hp + n * up, (n + 1) * dp + n * up])
    WHICH[t].update(P.argmax(0).tolist()); WHICH[t].update(M.argmax(0).tolist())
    return P.max(0), M.max(0)
WHICH = collections.defaultdict(collections.Counter)
if __name__ == "__main__":
    random.seed(int(_a[2]) if len(_a) > 2 else 1); bad = 0; cnt = 0; worst = 0.0
    for _ in range(int(_a[1])):
        T = random.randint(2, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
        x = np.random.rand(30); z = np.random.rand(30); U = np.vstack([np.c_[x, -z], np.c_[-z, x], [[1, 0], [0, 1], [-1, 0], [0, -1], [1, -1]]])
        for t in range(T):
            a = H.hD(t, ns, U); WHICH.clear(); b = rec(t, ns, U)
            for e, r in zip(a, b):
                d = np.abs(e - r) / np.maximum(np.abs(e), 1); cnt += len(d); bad += int((d > 1e-10).sum()); worst = max(worst, d.max())
    print(f"mixed and axis directions: {cnt} values, three-term recursion vs the 14 maps: mismatches {bad} (max relative difference {worst:.1e})")
def gap_big(N, seed=4):
    """big side (Lemma 82: u0 = (x, -z), x > z > 0; big direction u0 at even t, -u0 at odd t; value beta_t):
       beta_t - h^D_t(big) = min( prod_{s=1..t}(n_s+1) x,  min_{1<=tau<=t} prod_{tau<s<=t}(n_s+1) beta_{tau-1} )"""
    random.seed(seed); bad = 0; cnt = 0; first = 0
    for _ in range(N):
        T = random.randint(2, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
        x = random.random() + 0.01; z = x * random.random(); U = np.array([[x, -z]]); be = []
        for t in range(T):
            hp, hm = A.h_pair(t, ns, U); dp, dm = H.hD(t, ns, U); big, dbig = (hp[0], dp[0]) if t % 2 == 0 else (hm[0], dm[0]); be.append(big)
            cand = [np.prod([ns[s] + 1 for s in range(1, t + 1)]) * x] + [np.prod([ns[s] + 1 for s in range(tau + 1, t + 1)]) * be[tau - 1] for tau in range(1, t + 1)]
            cnt += 1; bad += abs((big - dbig) - min(cand)) > 1e-9 * big; first += int(np.argmin(cand) == 0)
    print(f"gap on the big side = min of the stop chains: {cnt} cases, mismatches {bad}; the first-letter chain is the minimum in {first}")
if __name__ == "__main__": gap_big(int(_a[1]) * 5)
def gap_small(N, seed=6):
    """smaller side (direction w_t = -u0 at even t, u0 at odd t; value s_t; w+ = z at even t, x at odd t):
       G_t = s_t - h^D_t(w_t) >= min( w_t+, s_{t-1}, (n_t+1) G_{t-1} ),  G_0 = z;  how often equality holds."""
    random.seed(seed); bad = 0; cnt = 0; eq = 0; which = collections.Counter()
    for _ in range(N):
        T = random.randint(2, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
        x = random.random() + 0.01; z = x * random.random(); U = np.array([[x, -z]]); G = None; sprev = None
        for t in range(T):
            hp, hm = A.h_pair(t, ns, U); dp, dm = H.hD(t, ns, U); s, sd = (hm[0], dm[0]) if t % 2 == 0 else (hp[0], dp[0]); g = s - sd
            if t == 0: bad += abs(g - z) > 1e-9; G = g; sprev = s; continue
            wp = z if t % 2 == 0 else x; c = [wp, sprev, (ns[t] + 1) * G]; lb = min(c); cnt += 1
            bad += g < lb - 1e-10 * s; e = abs(g - lb) <= 1e-10 * s; eq += e      # g is a difference of numbers of size s
            if e: which[int(np.argmin(c))] += 1
            G = g; sprev = s
    print(f"gap on the smaller side >= min(w+, s_(t-1), (n+1) G_(t-1)): {cnt} cases, violations {bad}; equality in {eq} (by term: {dict(which)})")
if __name__ == "__main__": gap_small(int(_a[1]) * 5)
