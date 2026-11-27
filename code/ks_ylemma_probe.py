"""Probe the Y-interval lemma: for every middle generator letter (f/e part y -> (fe + ee*y)/ff) and y in {lo, hi},
   H(hi) = -n - (n+1) hi  <=  image  <=  U = max(-(n+1) lo, n + 1 + n hi).
Random points in the region n >= 1, lo <= -1 <= 1 <= hi, M = max(|lo|, hi) <= rmax * min(|lo|, hi), W >= 2 n M - 1."""
import pickle, random, sympy as sp
from ks_dead_thr import CM
random.seed(1); bad = {}
for rmax in (1.5, 2.0, 3.0):
    cnt = 0
    for _ in range(40000):
        n = random.choice([1, 2, 3, 4, 5, 8, 13]); a = random.uniform(1, 200); b = random.uniform(a / rmax, a * rmax)
        lo, hi = (-a, b) if random.random() < .5 else (-b, a)
        M = max(-lo, hi); Wv = (2 * n * M - 1) * random.choice([1, 1, 1.001, 1.5, 3])
        Hm, U = -n - (n + 1) * hi, max(-(n + 1) * lo, n + 1 + n * hi)
        for k, d in enumerate(CM):
            g = lambda key: d[key](n, Wv) if key in d else 0.0
            ff = g('ff')
            if not ff: continue
            for y in (lo, hi):
                im = (g('fe') + g('ee') * y) / ff
                if im < Hm - 1e-9 * abs(Hm) or im > U + 1e-9 * abs(U):
                    cnt += 1; bad.setdefault((rmax, k), (n, lo, hi, Wv, im, Hm, U))
    print(f"rmax {rmax}: violations {cnt}", sorted({k for (r, k) in bad if r == rmax}))
for key, v in list(bad.items())[:8]: print(key, v)
