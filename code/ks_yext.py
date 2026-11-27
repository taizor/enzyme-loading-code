"""Which generator letters attain the ends of the reachable f/e ratio interval Y_t (all words) at each tier."""
import sys, random
from ks_dead_thr import CF, CM
from ks_rule import forms
def run(ns, Wv, show=True):
    T = len(ns); L = T - 1; g = lambda d, k, t: d[k](ns[t], Wv) if k in d else 0.0
    c = [(g(d, 'fe', 0) / g(d, 'ff', 0), k) for k, d in enumerate(CF) if g(d, 'ff', 0)]
    lo, hi = min(c), max(c); out = [(lo, hi)]
    for t in range(1, L):
        c = []
        for k, d in enumerate(CM):
            ff = g(d, 'ff', t)
            if ff:
                for y, s in ((lo[0], 'lo'), (hi[0], 'hi')): c.append(((g(d, 'fe', t) + g(d, 'ee', t) * y) / ff, f"{k}({s})"))
        c.sort(); lo, hi = c[0], c[-1]
        lo_ties = [x[1] for x in c if abs(x[0] - lo[0]) < 1e-9]; hi_ties = [x[1] for x in c if abs(x[0] - hi[0]) < 1e-9]
        out.append((lo, hi))
        if show: print(f"  tier {t}: lo {lo[0]:.4f} by {lo_ties}   hi {hi[0]:.4f} by {hi_ties}")
    return out
if __name__ == "__main__":
  random.seed(int(sys.argv[2]))
  for _ in range(int(sys.argv[1])):
    ns = [random.randint(1, 4) for _ in range(6)]; Wv = max(forms(ns)); print(ns, "W =", Wv); run(ns, Wv)
