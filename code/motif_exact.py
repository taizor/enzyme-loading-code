"""EXACT position certificate at W_c = max(a, W_rr), W_rr = largest root of W^2 - (nu-1)(nd+2)W - (2nu-1)(nd+1):
every coefficient, at every one of the 9^(nu+nd) rung-box vertices, is evaluated as an integer polynomial in W and its
sign at W_c decided exactly (W_c integer, or W_c = (m + sqrt(d))/2).  Also reports a strictly negative vertex value
just below W_c (sharpness of the certificate)."""
import sys, time, itertools, numpy as np, sympy as sp_
from motif_vertex2 import FWD, BWD
from motif_vertex2 import load as _load
from gencert4 import qsign
Ws = sp_.Symbol("W")
def run(nu, nd):
    t0 = time.time()
    a = nd * (nu + 2) - 1; m = (nu - 1) * (nd + 2); c0 = (2 * nu - 1) * (nd + 1)
    d = m * m + 4 * c0; Wrr = (m + d ** 0.5) / 2
    conc, terms, allv, uniq, F, bad = _load(nu, nd)
    polys = [sp_.Poly(c, Ws) for c in uniq]; deg = max(p.degree() for p in polys)
    fns = [sp_.lambdify(allv, [p.coeff_monomial(Ws ** j) for j in range(deg + 1)], "numpy") for p in polys]
    VX = sorted(set(FWD) | set(BWD)); n = nu + nd
    use_int = a >= Wrr; worst_below = 0.0; nneg = 0; nzero = 0
    combos = itertools.product(VX, repeat=n)
    # W_c as (alpha + beta sqrt(d)) / q
    if use_int: al, be, dd, q = a, 0, 1, 1
    else: al, be, dd, q = m, 1, d, 2
    # powers (alpha + beta sqrt d)^j = A_j + B_j sqrt d ; value*q^deg = sum c_j A_j q^(deg-j) + sqrt d * sum c_j B_j q^(deg-j)
    PA, PB = [1], [0]
    for j in range(deg): PA.append(PA[-1] * al + PB[-1] * be * dd); PB.append(PA[-2] * be + PB[-1] * al)
    Wb = (al + be * dd ** 0.5) / q * (1 - 1e-7)
    while True:
        chunk = list(itertools.islice(combos, 100000))
        if not chunk: break
        V = np.array([[v for vert in c for v in vert] for c in chunk], float)
        for f in fns:
            cj = [np.rint(np.broadcast_to(np.asarray(x, float), (len(V),))).astype(np.int64) for x in f(*V.T)]
            A = sum(cj[j] * (PA[j] * q ** (deg - j)) for j in range(deg + 1))
            B = sum(cj[j] * (PB[j] * q ** (deg - j)) for j in range(deg + 1))
            assert np.abs(A).max() < 2 ** 31 and np.abs(B).max() < 2 ** 31
            A2 = A * A; dB2 = dd * B * B
            sg = np.where(B == 0, np.sign(A), np.where(A == 0, np.sign(B), np.where(np.sign(A) == np.sign(B), np.sign(A),
                 np.where(A2 > dB2, np.sign(A), np.where(A2 < dB2, np.sign(B), 0)))))
            nneg += int((sg < 0).sum()); nzero += int((sg == 0).sum())
            below = sum(cj[j].astype(float) * Wb ** j for j in range(deg + 1))
            worst_below = min(worst_below, float(below.min()))
    Wc = (al + be * dd ** 0.5) / q
    print(f"({nu},{nd}): a = {a}, W_rr = {Wrr:.6f}, W_c = {Wc:.6f} ({'a' if use_int else 'W_rr'}); {len(uniq)} coefficients x {9**n} vertices: "
          f"negative at W_c: {nneg}, exactly zero: {nzero}; min just below W_c: {worst_below:+.3e} ({time.time()-t0:.0f}s)", flush=True)
for spec in sys.argv[1:]:
    run(*(int(v) for v in spec.split(",")))
