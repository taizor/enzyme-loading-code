"""Support of S (composed suffix similarities, free start) in mixed directions: is it attained at the two alternating
carrier words?  u = (beta; gamma), gamma = (x, -z) or (-z, x), x, z >= 0.  Exploration.  Usage: ksp_ssupport.py nsizes [seed]"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "rec"]
import numpy as np, random, collections
import ksp_shull as SH
def alt(ns, first):   # first = 0: start with c10/00 (0,-n); 1: c10/01 (-n,0)
    G, V = 1.0, np.zeros(2)
    for t, n in enumerate(ns):
        v = np.array([0.0, -n]) if (t + first) % 2 == 0 else np.array([-n, 0.0]); G, V = -(n + 1) * G, -(n + 1) * V + v
    return G, V
random.seed(int(_a[2]) if len(_a) > 2 else 1); st = collections.Counter(); worst = collections.defaultdict(float)
for _ in range(int(_a[1])):
    k = random.randint(1, 6); ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(k)]
    P = np.array([p for p, _ in SH.hull_words(ns)]); alts = [alt(ns, 0), alt(ns, 1)]; Pi = np.prod([n + 1 for n in ns])
    for _ in range(40):
        x, z = random.random(), random.random(); gam = np.array([x, -z]) if random.random() < 0.5 else np.array([-z, x])
        for ratio in (0, 0.3, 1, 3, 10, 100):
            for sg in (1, -1):
                be = sg * ratio * max(x, z); sup = (P @ np.array([be, gam[0], gam[1]])).max()
                a = max(be * G + gam @ V for G, V in alts); key = (k % 2, sg * (-1) ** k, ratio)
                st[key + (abs(sup - a) <= 1e-9 * max(1, abs(sup)),)] += 1; worst[key] = max(worst[key], (sup - a) / (Pi * (abs(be) + max(x, z))))
print("key = (parity of the number of tiers, sign(beta) x (-1)^tiers, |beta|/max|gamma|): attained at an alternating word / not; max relative gap")
for key in sorted(worst): print("  ", key, st[key + (True,)], st[key + (False,)], f"{worst[key]:.3f}")
