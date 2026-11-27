"""Every-tier sharing: reachable f/e ratio y = x_e/x_f split by whether K is alive (entered and not killed since) or dead,
at given sizes and W.  Entering letters: mid 17-26 (first 3-7); carrying: mid 7-16; killing: mid 1-6 (first 1, 2 start dead).
Prints the ranges and the f/e-part condition fb + eb*y >= 0 at the last letter for dead and for alive words.
Usage: ks_yranges.py n0,n1,... [W]"""
import sys, pickle, sympy as sp
from ks_tletters import STATES, W, n
from ks_rule import forms
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}
FIRST, MID, LAST = (pickle.load(open(f"ks_tgens_{x}.pkl", "rb")) for x in ("first", "mid", "last"))
ns = [int(x) for x in sys.argv[1].split(",")]; T = len(ns); L = T - 1
Wv = float(sys.argv[2]) if len(sys.argv) > 2 else max(forms(ns))
def ent(Ld, t, p, q):
    for (a, b), e in Ld.items():
        if nm[a] == p and nm[b] == q: return float(sp.sympify(e).subs({n: ns[t], W: Wv}))
    return 0.0
def kind(k, first=False):
    if first: return "enter" if k in (3, 4, 5, 6, 7) else ("dead" if k in (1, 2) else "trivial")
    return "enter" if k >= 17 else ("carry" if k >= 7 else "kill")
Y = {"dead": set(), "alive": set()}
for k, Ld in enumerate(FIRST):
    kd = kind(k, True)
    if kd == "trivial" or ent(Ld, 0, 'f', 'f') == 0: continue
    Y["dead" if kd == "dead" else "alive"].add(ent(Ld, 0, 'f', 'e') / ent(Ld, 0, 'f', 'f'))
rng = lambda S: (min(S), max(S)) if S else None
print(f"W = {Wv}; tier 0: dead {rng(Y['dead'])} alive {rng(Y['alive'])}")
for t in range(1, L):
    new = {"dead": set(), "alive": set()}
    for st in ("dead", "alive"):
        if not Y[st]: continue
        lo, hi = rng(Y[st])
        for k, Ld in enumerate(MID):
            ff = ent(Ld, t, 'f', 'f')
            if ff == 0: continue
            a, b = ent(Ld, t, 'f', 'e') / ff, ent(Ld, t, 'e', 'e') / ff
            kd = kind(k); ns_ = "alive" if kd == "enter" else ("dead" if kd == "kill" else st)
            new[ns_] |= {a + b * lo, a + b * hi}
    Y = {s: set(rng(v)) if v else set() for s, v in new.items()}
    print(f"tier {t}: dead {rng(Y['dead'])} alive {rng(Y['alive'])}")
for st in ("dead", "alive"):
    lo, hi = rng(Y[st]); worst = []
    for k, Ld in enumerate(LAST):
        fb, eb = ent(Ld, L, 'f', 'b'), ent(Ld, L, 'e', 'b')
        if fb or eb: worst.append((min(fb + eb * lo, fb + eb * hi), k))
    print(st, "min of fb + eb*y over last letters:", min(worst))
