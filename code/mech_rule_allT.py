"""Mechanism coefficient for EVERY grammar word and every T, from the 4-state transfer with a rule-determined vertex.
Form invariant: a state [1, s(v+1), *, *] with s = +1 ('+form') or -1 ('-form'), v = current word value.
  start   : uPX left at q0 = -1, kappa0 = n0 -> [1, n0+1, 1, W+n0+1]  (+form, v = n0);
            d-first word: XKX left at x0 = p0 = 0, kappa0 = n0 -> (W+1)[1, n0, 0, 0]  (+form, v = n0 - 1);
  f  (PX, xi = -n-1): +form -> +form, v -> n(v+2);
  g/m (KX, xi = +n) : +form -> -form with v -> g(v);  -form -> +form with v -> m(v);
  X  (letter before d; xi = -n keeps the form, xi = +n flips it): v -> d(f(v)) from +form, d(f0(v)) from -form;
     the sign is chosen so that the form after X is +form iff the suffix S has even length;
  last tier: ends in d -> X,PX end at (x, q) = (0, n-1) from +form or (n, -1) from -form;
             else      -> KX,PX end at (p, q) = (n, -1) (the last letter m reads the -form).
Claim: the coefficient is exactly W - K_w ((W+1)(W - K_w) for the d-first word).  Usage: mech_rule_allT.py Tmax"""
import sys, sympy as sp
from casc_grammar2 import words, ev
from chain_transfer4 import A
W = sp.Symbol("W")
def coef(word, T):
    n = sp.symbols(f"n0:{T}"); lets = list(word); di = lets.index("d"); tl = [x for x in lets if x != "d"]
    S_len = len(lets) - di - 1
    if di == 0:
        v = (W + 1) * sp.Matrix([[1, n[0], 0, 0]]); form = 1
    else:
        v = sp.Matrix([[1, n[0] + 1, 1, W + n[0] + 1]]); form = 1
    last = T - 1
    for t in range(1, T - 1):
        L_ = tl[t - 1]
        if t == di:                               # the X tier (its letter is f or f0, then d)
            want = 1 if S_len % 2 == 0 else -1
            sgn = -1 if want == form else 1       # xi = -n keeps the form, xi = +n flips it
            v = v * A("X", sgn * n[t]); form = want
        elif L_ == "f":
            v = v * A("PX", -n[t] - 1)
        else:                                     # g or m
            v = v * A("KX", n[t]); form = -form
    nL = n[last]
    if di == T - 1:                               # word ends with d: X, PX end; r from tight_check.right_vec
        x, q = (0, nL - 1) if form == 1 else (nL, -1)
        r = sp.Matrix([W + x - q, x - q - 1, 0, 0])
    else:
        p, q = nL, -1; d_ = p - q
        r = sp.Matrix([W + d_, d_, d_, W + d_])
    g = sp.expand((v * r)[0]); K = sp.expand(ev(tuple(word), list(n)))
    base = (W + 1) * (W - K) if di == 0 else W - K
    return sp.cancel(g / base)
if __name__ == "__main__":
    for T in range(2, int(sys.argv[1]) + 1):
        res = [coef(w, T) for w in words(T)]
        ok = sum(1 for r in res if r == 1)
        print(f"T = {T}: {len(res)} words, coefficient = W - K_w exactly for {ok}; others: {[(' '.join(w), r) for w, r in zip(words(T), res) if r != 1][:3]}", flush=True)
