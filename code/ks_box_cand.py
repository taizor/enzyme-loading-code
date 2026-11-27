"""Which carrier letters attain the ends of the backward box (p, q) and the s-interval, and which last letters start them."""
import sys, random, collections
from ks_dead_thr import CM, CL
from ks_rule import forms
random.seed(int(sys.argv[1])); C = collections.Counter(); S0 = collections.Counter()
for _ in range(int(sys.argv[2])):
    T = random.randint(4, 9); ns = [random.randint(1, 6) if random.random() < .8 else random.randint(7, 30) for _ in range(T)]
    L = T - 1; Wv = max(forms(ns)) * random.choice([1, 1, 1.5, 4]); g = lambda d, k, t: d[k](ns[t], Wv) if k in d else 0.0
    st = [(g(d, 'fb', L) / g(d, 'cb', L), g(d, 'eb', L) / g(d, 'cb', L), g(d, 'db', L) / g(d, 'cb', L), k) for k, d in enumerate(CL) if g(d, 'cb', L) > 0]
    for j, nmx in ((0, 'p'), (1, 'q'), (2, 's')):
        S0.update({(nmx, 'min', x[3]) for x in st if x[j] == min(y[j] for y in st)}); S0.update({(nmx, 'max', x[3]) for x in st if x[j] == max(y[j] for y in st)})
    P = (min(x[0] for x in st), max(x[0] for x in st)); Q = (min(x[1] for x in st), max(x[1] for x in st)); Sg = (min(x[2] for x in st), max(x[2] for x in st))
    for t in range(L - 1, 0, -1):
        cand = {'p': [], 'q': [], 's': []}
        for k in range(7, 17):
            d = CM[k]; ff, fe, ee, dd, dc, cc = (g(d, x, t) for x in ("ff", "fe", "ee", "dd", "dc", "cc"))
            for ip, p in enumerate(P):
                for iq, q in enumerate(Q): cand['p'].append(((ff * p + fe * q) / cc, (k, 'pq'[0] + 'lh'[ip] + 'lh'[iq])))
            for iq, q in enumerate(Q): cand['q'].append((ee * q / cc, (k, 'lh'[iq])))
            for i_, s in enumerate(Sg): cand['s'].append(((dd * s + dc) / cc, (k, 'lh'[i_])))
        for v in 'pqs':
            lo_, hi_ = min(cand[v])[0], max(cand[v])[0]; tol = 1e-12 * max(abs(lo_), abs(hi_), 1e-300)
            C.update({(v, 'min', lab) for x, lab in cand[v] if x <= lo_ + tol}); C.update({(v, 'max', lab) for x, lab in cand[v] if x >= hi_ - tol})
            if v == 'p': P = (lo_, hi_)
            elif v == 'q': Q = (lo_, hi_)
            else: Sg = (lo_, hi_)
print("start:", sorted(S0.items())); 
for k, v in sorted(C.items()): print(k, v)
