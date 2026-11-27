"""Hull relaxation: upstream positions a, kappa, p in [0, n], q in [-1, n-1]; downstream b, g in [0, m], h in [-1, m-1]
(independent).  Formulas are translation invariant per chain and multi-affine in positions -> min at interval endpoints.
Reports formulas negative at W_c = max(a, W_rr) for some (n, m) <= NMAX."""
import sys, pickle, itertools, math, sympy as sp
from univ_coef import W, kap
F = pickle.load(open('univ_formulas.pkl', 'rb'))
NM = int(sys.argv[1]) if len(sys.argv) > 1 else 20
def rng(x, n, m):
    c = str(x)[0] if x != kap else 'k'
    return {'a': (0, n), 'k': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1)}[c]
def Wc(n, m):
    a = m * (n + 2) - 1; B = (n - 1) * (m + 2); C = (2 * n - 1) * (m + 1)
    return max(a, (B + math.sqrt(B * B + 4 * C)) / 2)
bad = {}
for idx, (pat, s) in enumerate(F):
    e = sp.sympify(s, locals={'W': W, 'kappa': kap}); xs = sorted(e.free_symbols - {W}, key=str)
    f = sp.lambdify([W] + xs, e, 'math')
    for n in range(1, NM + 1):
        for m in range(1, NM + 1):
            w = Wc(n, m)
            v = min(f(w, *vals) for vals in itertools.product(*[rng(x, n, m) for x in xs])) if xs else f(w)
            if v < -1e-9 * w ** 3:
                bad.setdefault(idx, []).append((n, m, round(v, 3)))
print(f"{len(F)} formulas; failing the hull relaxation: {len(bad)}")
for idx, l in bad.items():
    print(idx, ' '.join(str(v[0]) + str(v[1]) if isinstance(v, tuple) else v for v in F[idx][0]), ':', sp.factor(sp.sympify(F[idx][1])), '| e.g.', l[:3], len(l))
