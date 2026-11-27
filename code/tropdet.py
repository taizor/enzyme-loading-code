"""Exact leading term of e_r * prod(x) along a monomial curve WITHOUT the Cauchy-Binet expansion.

Lemma 1b: replacing the rows Prow of J = S K X^{-1} by the conservation laws L gives det G = det L[:,Prow] e_r(J).
Multiplying column j by x_j:  e_r(J) prod(x) = det H / det L[:,Prow],  H = [ (S K)_i,:  (i not in Prow) ;  (L X)_i,: ].
Along the curve every variable is c t^w (exponents in hundredths): the smaller rate of each reaction = t^w / 2,
the larger = smaller + |J| (|J| = 1 per conversion on the family), x = t^w, [E] = t^{w_u} + W * sum_C t^{w_C}.
Each entry of H is then a finite sum of powers of t with coefficients in Q[W].  With dual potentials (u_i, v_j) of
the max-weight assignment on the entry degrees,  det H = t^{sum u + sum v} (det H0 + o(1)),  H0 = leading
coefficients on the tight entries (deg = u_i + v_j), zero elsewhere.  If det H0 is not identically zero it is the
exact leading coefficient (a polynomial in W) of e_r prod(x) det L[:,Prow].  Cost: one small LP + one det."""
import numpy as np, sympy as sp_
from fractions import Fraction
from collections import defaultdict
from scipy.optimize import linprog
from famlaws import build_ext, family_laws

W = sp_.Symbol("W")


def lead_term(conv, sigma, wx, wrate, full=True, ret=False):
    crn, species = build_ext(conv)
    n, R = crn.nu_p.shape
    S = (crn.nu_m - crn.nu_p).astype(int); nup = np.rint(crn.nu_p).astype(int); num = np.rint(crn.nu_m).astype(int)
    L, _, _ = family_laws(crn); L = np.rint(L).astype(int); k = L.shape[0]
    r = n - k
    enz = sorted({E for E, _, _ in conv})
    # rates as Laurent polys: dict exp -> Fraction
    f = []; b = []
    for q in range(R):
        c = q // 2; sm = {wrate[q]: Fraction(1, 2)}
        lg = dict(sm); lg[0] = lg.get(0, 0) + 1
        if sigma[c] > 0: f.append(lg); b.append(sm)
        else: f.append(sm); b.append(lg)
    # concentrations: dict exp -> sympy coefficient
    xs = []
    for s in species:
        if s in enz:
            d = defaultdict(lambda: sp_.Integer(0)); d[wx[f"u_{s}"]] += 1
            for C in species:
                if C.startswith(s + ":"): d[wx[C]] += W
            xs.append(dict(d))
        else:
            xs.append({wx[s]: sp_.Integer(1)})
    # choose law rows: pivots with det L[:,P] != 0 (greedy)
    import itertools
    Prow = None
    for P in itertools.combinations(range(n), k):
        if abs(round(np.linalg.det(L[:, list(P)]))) >= 1: Prow = P; break
    detLP = int(round(np.linalg.det(L[:, list(Prow)])))
    H = [[None] * n for _ in range(n)]
    li = 0; rowmap = {}
    for i in range(n):
        if i in Prow: rowmap[i] = ("L", Prow.index(i))
        else: rowmap[i] = ("S", i)
    for i in range(n):
        kind, idx = rowmap[i]
        for j in range(n):
            d = defaultdict(lambda: sp_.Integer(0))
            if kind == "S":
                for q in range(R):
                    if S[idx, q] == 0: continue
                    if int(nup[j, q]):
                        for e, cf in f[q].items(): d[e] += int(S[idx, q]) * int(nup[j, q]) * sp_.Rational(cf.numerator, cf.denominator)
                    if int(num[j, q]):
                        for e, cf in b[q].items(): d[e] -= int(S[idx, q]) * int(num[j, q]) * sp_.Rational(cf.numerator, cf.denominator)
            else:
                if L[idx, j]:
                    for e, cf in xs[j].items(): d[e] += int(L[idx, j]) * cf
            d = {e: sp_.expand(v) for e, v in d.items() if sp_.expand(v) != 0}
            H[i][j] = d
    deg = np.full((n, n), -10 ** 7, dtype=float)
    for i in range(n):
        for j in range(n):
            if H[i][j]: deg[i, j] = max(H[i][j])
    # dual of max-weight assignment: min sum u + sum v  s.t. u_i + v_j >= deg_ij (finite entries)
    rows, cols = np.where(deg > -10 ** 6)
    A = np.zeros((len(rows), 2 * n)); bnd = -deg[rows, cols]
    for t, (i, j) in enumerate(zip(rows, cols)): A[t, i] = -1; A[t, n + j] = -1
    res = linprog(np.ones(2 * n), A_ub=A, b_ub=bnd, bounds=[(None, None)] * (2 * n), method="highs")
    uv = np.rint(res.x).astype(int); top = int(uv.sum())
    H0 = sp_.zeros(n, n)
    for i, j in zip(rows, cols):
        if int(deg[i, j]) == uv[i] + uv[n + j]: H0[i, j] = H[i][j][int(deg[i, j])]
    if ret: return dict(H0=H0, H=H, species=species, Prow=Prow, uv=uv, deg=deg, L=L, detLP=detLP, r=r)
    D = sp_.factor(H0.det(method="berkowitz"))
    if D == 0 and full:
        D, top = full_det(H, n)
    return D, top, detLP, r


def full_det(H, n):
    """Exact det H as a polynomial in T = t^(g/100) and W.  det H is multilinear in the columns and W enters only
    through the enzyme columns of the law rows, so deg_W <= number of enzymes: evaluate exactly at W = 0..d+1
    (univariate Bareiss over QQ[T]) and interpolate in W.  Returns (leading coefficient in Q[W], leading exponent)."""
    from math import gcd
    from sympy.polys.matrices import DomainMatrix
    from sympy import QQ
    T = sp_.Symbol("T")
    exps = [e for i in range(n) for j in range(n) for e in H[i][j]]
    g = 0
    for e in exps: g = gcd(g, e)
    g = g or 1
    shift = [min((e for j in range(n) for e in H[i][j]), default=0) for i in range(n)]
    dW = max(sp_.Poly(c, W).degree() if c.has(W) else 0 for i in range(n) for j in range(n) for c in H[i][j].values())
    ncolW = sum(1 for j in range(n) if any(c.has(W) for i in range(n) for c in H[i][j].values()))
    deg = ncolW * dW
    dom = QQ[T]
    vals = []
    for w0 in range(deg + 2):
        rows = []
        for i in range(n):
            row = []
            for j in range(n):
                expr = sum(sp_.sympify(c).subs(W, w0) * T ** ((e - shift[i]) // g) for e, c in H[i][j].items()) if H[i][j] else 0
                row.append(dom.from_sympy(sp_.expand(expr)))
            rows.append(row)
        vals.append(dom.to_sympy(DomainMatrix(rows, (n, n), dom).det()))
    d = sp_.expand(sp_.interpolate(list(zip(range(deg + 2), vals)), W))
    P = sp_.Poly(d, T)
    lead_deg = P.degree()
    lc = sp_.factor(P.coeff_monomial(T ** lead_deg))
    return lc, (lead_deg * g + sum(shift))


if __name__ == "__main__":
    import sys
    from face_gen import directions
    nu, nd = int(sys.argv[1]), int(sys.argv[2])
    for kind in (sys.argv[3].split(",") if len(sys.argv) > 3 else ["fwd", "rev"]):
        conv, sigma, wx, wrate = directions(nu, nd, kind)
        D, top, detLP, r = lead_term(conv, sigma, wx, wrate)
        stab = sp_.factor((-1) ** r * D / detLP)
        print(f"({nu},{nd}) {kind}: leading order t^{top/100:+.2f}; (-1)^r e_r prod x leading coefficient = {stab}", flush=True)
