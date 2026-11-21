"""Lemma 113 (support of S with a free start, mixed directions), exact integer check against all 28 letters.
u = (beta; gamma), gamma = (x, -z) or (-z, x), x, z >= 0, beta >= 2 max(x, z) - min(x, z), beta > 0.
sigma_k = support of S over k tiers:  sigma_t(u) = max over letters (g, v) of [ g sigma_{t-1}(u) if g >= 0 else |g| sigma_{t-1}(-u) ] + gamma.v,
sigma_0(u) = beta, sigma_0(-u) = -beta.
Claim: with b_0 = beta, b_t = (n_t+1) b_{t-1} + n_t c_t, c_t = x (t odd), z (t even):
   sigma_t((-1)^t u) = b_t   and   sigma_t((-1)^t u) - sigma_t(-(-1)^t u) >= |x - z|   for every t >= 1.
Also reports how often the claim fails when beta is smaller.   Usage: ksp_lemma113.py ncases [seed]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import random, sympy as sp
import ksp_l1class as A
U = A.L1[0:3]; LET = []
for Lt, (vb, ch) in A.LET["mid"]:
    if len(vb) != 1: continue
    e = [sp.Poly(sp.sympify(Lt.get(k, 0)).subs(A.W, 0) if False else sp.sympify(Lt.get(k, 0)), A.n) for k in ((U[1], U[1]), (U[0], U[1]), (U[0], U[2]))]
    assert all(A.W not in p.free_symbols for p in e)
    LET.append(tuple(sp.lambdify(A.n, p.as_expr(), "math") for p in e))
def step(n, p, q, g1, g2):
    cp, cq = [], []
    for g, a, b in LET:
        gg, aa, bb = int(g(n)), int(a(n)), int(b(n)); off = g1 * aa + g2 * bb
        cp.append((gg * p if gg >= 0 else -gg * q) + off); cq.append((gg * q if gg >= 0 else -gg * p) - off)
    return max(cp), max(cq)
if __name__ == "__main__":
    random.seed(int(_a[2]) if len(_a) > 2 else 1); N = int(_a[1]); bad = 0; steps = 0; small = [0, 0]
    for _ in range(N):
        k = random.randint(1, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 40]) for _ in range(k)]
        x, z = random.randint(0, 50), random.randint(0, 50)
        if x == z == 0: continue
        gam = (x, -z) if random.random() < 0.5 else (-z, x)
        for mode in ("ok", "small"):
            lo = 2 * max(x, z) - min(x, z)
            be = lo + random.choice([0, 0, 1, 5, 1000]) if mode == "ok" else random.randint(0, max(lo - 1, 0))
            if be == 0: continue
            p, q, b = be, -be, be; fail = False
            for t, n in enumerate(ns, 1):
                p, q = step(n, p, q, *gam); b = (n + 1) * b + n * (x if t % 2 else z)
                big, sm = (p, q) if t % 2 == 0 else (q, p)
                if not (big == b and big - sm >= abs(x - z)): fail = True
                if mode == "ok": steps += 1
            if mode == "ok": bad += fail
            else: small[0] += 1; small[1] += fail
    print(f"28 letters; {N} random segments (1-9 tiers, sizes up to 40), {steps} steps with beta >= 2 max - min: violations {bad}")
    print(f"with 0 < beta < 2 max - min: the claim fails in {small[1]} of {small[0]} cases")
def other_side(N, seed=2):
    """Corollary: the other side equals the two-term recursion s_t = max(n b_{t-1} + (n+1) e_t, (n+1) s_{t-1} + n f_t),
    e_t = x (t odd), z (t even), f_t = z (t odd), x (t even), s_0 = -beta: one map of ratio +n at some tier, carriers elsewhere."""
    random.seed(seed); bad = 0; steps = 0; where = {}
    for _ in range(N):
        k = random.randint(1, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 40]) for _ in range(k)]
        x, z = random.randint(0, 50), random.randint(0, 50)
        if x == z == 0: continue
        gam = (x, -z) if random.random() < 0.5 else (-z, x); be = 2 * max(x, z) - min(x, z) + random.choice([0, 0, 1, 5, 1000])
        p, q, b, s = be, -be, be, -be; last = 0
        for t, n in enumerate(ns, 1):
            p, q = step(n, p, q, *gam)
            c1 = n * b + (n + 1) * (x if t % 2 else z); c2 = (n + 1) * s + n * (z if t % 2 else x)
            s = max(c1, c2); last = t if c1 >= c2 else last; b = (n + 1) * b + n * (x if t % 2 else z)
            sm = p if t % 2 else q; steps += 1; bad += sm != s
        where[k - last] = where.get(k - last, 0) + 1
    print(f"other side = one-keep recursion: {steps} steps, violations {bad}; tiers between the keep and the top: {dict(sorted(where.items()))}")
if __name__ == "__main__": other_side(int(_a[1]))
