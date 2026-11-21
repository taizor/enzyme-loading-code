# every similarity hull vertex (all words / all-C0 words) lies in conv(two alternating words  U  Q(r)),  Q(r) = {|G| <= rP, |G|+|V|_1 <= 2P-1}
import sys, random
sys.argv = ["x", "1,1", "1"]
import numpy as np, os, ksp_risej_dec2 as D
from scipy.optimize import linprog
src = open("diag_d/pw_superset.py").read(); i = src.index("def sup2"); k = src.index('if os.environ.get("SUPERSET") == "2"')
exec(src[i:k])
import os; WHICH = int(os.environ.get('WHICH', '2')); random.seed(5); bad = 0; tot = 0
for it in range(int(os.environ.get('NIT', '400'))):
    kk = random.randint(1, 6); seg = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(kk)]
    for c0 in (False, True):
        Vt = np.array((sup3 if WHICH == 3 else sup2)(seg, c0=c0)); H = D.svert2(seg)[0] if c0 else D.svert(seg)
        for s in H:
            tot += 1
            r = linprog(np.zeros(len(Vt)), A_eq=np.vstack([Vt.T, np.ones(len(Vt))]), b_eq=np.append(np.array(s, float), 1.0), bounds=(0, None), method="highs")
            if r.status != 0: bad += 1; print("outside", seg, c0, s) if bad < 8 else None
print(f"{tot} hull vertices tested; outside the superset: {bad}")
