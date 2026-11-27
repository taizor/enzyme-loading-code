"""For each wrong-signed monomial: is its exponent vector in the convex hull of the right-signed exponents?
If not, the polynomial is negative along a monomial curve x = t^w (t -> inf) => a genuine wrong-sign direction.
Prints, for one outside monomial, a separating weight vector w (the direction to follow)."""
import sys, numpy as np, time
from scipy.optimize import linprog
from gencert import cert, MODULES
name = sys.argv[1]; w = float(sys.argv[2]); maxpat = int(sys.argv[3]) if len(sys.argv) > 3 else 1
import os; EARLY = os.environ.get('EARLY') == '1'
conv = MODULES[name]; weights = {f"{E}:{S}": w for E, S, _ in conv}
done = [0]


def hook(sigma, poly, rank):
    if done[0] >= maxpat: return 1
    done[0] += 1
    sg = (-1) ** rank
    vars_ = sorted({v for k in poly for v, _ in k})
    E = lambda k: np.array([dict(k).get(v, 0) for v in vars_], float)
    P = np.array([E(k) for k, c in poly.items() if sg * c > 0]); Ng = [(k, -sg * c) for k, c in poly.items() if sg * c < 0]
    outside = []
    for k, c in Ng:
        m = E(k)
        res = linprog(np.zeros(len(P)), A_eq=np.vstack([P.T, np.ones(len(P))]), b_eq=np.r_[m, 1],
                      bounds=[(0, None)] * len(P), method="highs")
        if res.status != 0:
            outside.append((k, c, m))
            if EARLY: break
    print(f"   sigma {tuple(int(v) for v in sigma)}: {len(Ng)} wrong-signed, {'>=1' if EARLY and outside else len(outside)} OUTSIDE the Newton polytope", flush=True)
    if outside:
        k, c, m = outside[0]
        # separating direction: maximise t s.t. w.m >= w.p + t for all positive p, |w| <= 1
        nv = len(vars_)
        A = np.hstack([P - m, np.ones((len(P), 1))])          # (p - m).w + t <= 0
        res = linprog(np.r_[np.zeros(nv), -1], A_ub=A, b_ub=np.zeros(len(P)), bounds=[(-1, 1)] * nv + [(None, 1)], method="highs")
        wv = res.x[:nv]
        print("      example outside:", k)
        print("      separating direction (variable: weight):", {v: round(x, 3) for v, x in zip(vars_, wv) if abs(x) > 1e-6})
    return len(outside)


t0 = time.time(); bad = cert(conv, (), weights, hook=hook)[0]
print(f"done ({time.time()-t0:.0f}s)")
