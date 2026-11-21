"""Support function of H_t in directions with two components of the same sign, u = (M, m), M >= m >= 0, as a max-plus
automaton on the two sides (big side B_t: + for even t, - for odd t; small side S_t), from Lemma 77:
   even t: B_t = max((n+1) B - n m, n S + (n+1) M),  S_t = max(n B - n m, (n+1) S + n M)
   odd t:  B_t = max((n+1) B + n M, n S - n m),      S_t = max(n B + (n+1) M, (n+1) S - n m)
   B_0 = (n_0+1) M - n_0 m,  S_0 = n_0 (M - m).
Each value is a max of linear forms alpha M - gamma m labelled by paths (F/f: stay on the side, K/k: change side).
 check N   compares the automaton with A.h_pair at N random sizes;
 survey N  lists the paths on the upper envelope over s = m/M in [0, 1].
Observed (survey): the big side is the beta path b F...F, sometimes with  b k(tier 1) f...f K(tier j) F...F;  the small side
 is b k(tier 1) f...f, sometimes with  b F...F k(tier j) f...f  or  s f...f  (start on the small side at tier 0).
Usage: ksp_samesign.py check|survey N"""
import sys, random, collections
import numpy as np
def run(ns, S_grid=None):
    S_grid = S_grid or [i / 400 for i in range(401)]
    def prune(L):
        L = list(set(L)); keep = set()
        for s in S_grid: keep.add(max(L, key=lambda p: (p[0] - p[1] * s, -len(p[2]))))
        return sorted(keep, key=lambda p: -p[0])
    n = ns[0]; B = [(n + 1, n, "b")]; S = [(n, n, "s")]
    for t in range(1, len(ns)):
        n = ns[t]
        if t % 2 == 0:
            nB = [((n + 1) * a, (n + 1) * g + n, p + "F") for a, g, p in B] + [(n * a + n + 1, n * g, p + "K") for a, g, p in S]
            nS = [(n * a, n * g + n, p + "k") for a, g, p in B] + [((n + 1) * a + n, (n + 1) * g, p + "f") for a, g, p in S]
        else:
            nB = [((n + 1) * a + n, (n + 1) * g, p + "F") for a, g, p in B] + [(n * a, n * g + n, p + "K") for a, g, p in S]
            nS = [(n * a + n + 1, n * g, p + "k") for a, g, p in B] + [((n + 1) * a, (n + 1) * g + n, p + "f") for a, g, p in S]
        B = prune(nB); S = prune(nS)
    return B, S
if __name__ == "__main__":
    mode, N = sys.argv[1], int(sys.argv[2]); random.seed(4)
    if mode == "check":
        sys.argv = ["x", "4", "1"]
        import ksp_l1class as A
        bad = 0; Sg = np.linspace(0, 1, 101)
        for _ in range(N):
            t = random.randint(0, 8); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(t + 1)]
            B, S = run(ns); U = np.c_[np.ones_like(Sg), Sg]; hp, hm = A.h_pair(t, ns, U)
            big, small = (hp, hm) if t % 2 == 0 else (hm, hp)
            vb = np.array([max(a - g * s for a, g, _ in B) for s in Sg]); vs = np.array([max(a - g * s for a, g, _ in S) for s in Sg])
            bad += int(np.abs(vb - big).max() > 1e-9 * np.abs(big).max() or np.abs(vs - small).max() > 1e-9 * np.abs(small).max())
        print(f"automaton vs Lemma 77 (h_pair): {N} sizes, mismatches {bad}")
    else:
        pat = collections.Counter()
        for _ in range(N):
            t = random.randint(1, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(t + 1)]
            B, S = run(ns)
            for side, L_ in (("big", B), ("small", S)):
                for a, g, p in L_:
                    k = [i for i, ch in enumerate(p) if ch == "k"]; K = [i for i, ch in enumerate(p) if ch == "K"]
                    shape = p[0] + ("" if not k else (" k@1" if k == [1] else " k@j")) + ("" if not K else " K@j") + (" (more)" if len(k) + len(K) > 2 else "")
                    pat[(side, shape)] += 1
        for k_, v in sorted(pat.items()): print(k_, v)
