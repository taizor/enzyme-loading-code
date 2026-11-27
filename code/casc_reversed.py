"""Doubly reversed quadratic for one phosphatase on T tiers (all tiers reversed except the last).
Target X0 . KX0_top . KX1..KX_{T-2} . KX_{T-1}_top . PX_{T-1}_0 at rung kinds (Bm1m2, B0m2, ..., B0m2, F11m1).
Computes the universal coefficient (symengine Cauchy-Binet), sigma-normalises it, evaluates at the vertex, and tests
Q(K_e) where K_e = word 'd m (g m)^k' (T even): conjecture Q(K_e) = -n0^2 prod_{t>=1}(n_t+1)."""
import sys, itertools, sympy as sp, symengine as se
from casc_univ import setup
from casc_univ_se import se_rows, coefficient_se
import casc_unsafe_proof as U
from casc_grammar2 import ev
W = sp.Symbol("W")
for T in [int(a) for a in sys.argv[1:]] or [2, 4, 6]:
    S = setup(T, ["P"] * T); R = se_rows(S); n = sp.symbols(f"n0:{T}", positive=True); U.NS[0] = n
    # sigma: coefficient of (D-1 distinct enzyme u's) x X_{T-1}
    sig = None
    for us in itertools.combinations(S["enz"], S["D"] - 1):
        c = coefficient_se(S, R, tuple(("u", E) for E in us) + (("X", T - 1, 1),))
        if c != 0: sig = 1 if float(c.subs({se.Symbol("W"): 1})) > 0 else -1; break
    mono = (("X", 0, 1), ("KX", 0, 1)) + tuple(("KX", t, 1) for t in range(1, T)) + (("PX", T - 1, 1),)
    c = sp.sympify(str(coefficient_se(S, R, mono))) * sig
    asg = {("X", 0, 1): 0, ("KX", 0, 1): "top", ("PX", T - 1, 1): 0}
    for t in range(1, T - 1): asg[("KX", t, 1)] = 0
    asg[("KX", T - 1, 1)] = "top"
    kinds = ("Bm1m2",) + ("B0m2",) * (T - 2) + ("F11m1",)
    if T == 2: kinds = ("Bm1m2", "F11m1")
    q = sp.factor(U.coef_at(c, asg, U.posf_of(kinds)))
    print(f"T = {T}: sigma = {sig}; coefficient at the doubly reversed vertex = {q}", flush=True)
    Q = sp.Poly(sp.expand(q), W)
    if Q.degree() == 2:
        Qm = sp.expand(q / Q.LC())
        word = ("d", "m") + ("g", "m") * ((T - 2) // 2)
        Ke = sp.expand(ev(word, list(n)))
        print(f"    monic Q = {sp.collect(Qm, W)}\n    Q(d m (gm)^k) = {sp.factor(Qm.subs(W, Ke))}", flush=True)
