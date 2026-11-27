"""Chain coefficients in deviation variables xi = position - kappa_t (middle tiers).
For a chain monomial (tier 0 end set E0, middle kinds k_1..k_{T-2}, last tier end set EL) compute the universal
coefficient (casc_univ_se engine), substitute middle positions pos = xi_t + k_t, and check that k_t drops out
(translation invariance).  Returns a symengine expression in W, xi_t, tier-0 / last-tier positions and k_0, k_{T-2}.
Usage (test): python3 chain_xi.py T"""
import sys, itertools, symengine as se, sympy as sp
from casc_univ import setup
from casc_univ_se import se_rows, coefficient_se
W = se.Symbol("W")
_cache = {}
def engine(T):
    if T not in _cache:
        S = setup(T, ["P"] * T); _cache[T] = (S, se_rows(S))
    return _cache[T]
SYM = {"X": "x", "KX": "p", "PX": "q"}
def mono_of(T, E0, kinds, EL):
    m = list(E0) + [(k, t, 1) for t, k in enumerate(kinds, 1)] + list(EL)
    return tuple(m)
def sigma(T):
    S, R = engine(T)
    for us in itertools.combinations(S["enz"], S["D"] - 1):
        c = coefficient_se(S, R, tuple(("u", E) for E in us) + (("X", T - 1, 1),))
        if c != 0: return 1 if float(c.subs({W: 1})) > 0 else -1
def coef_xi(T, E0, kinds, EL, sig=None):
    S, R = engine(T)
    c = coefficient_se(S, R, mono_of(T, E0, kinds, EL))
    if sig is None: sig = sigma(T)
    sub = {}
    for t, k in enumerate(kinds, 1):
        sub[se.Symbol(f"{SYM[k]}{t}_1")] = se.Symbol(f"xi{t}") + se.Symbol(f"k{t}")
    c2 = se.expand(c.subs(sub) * sig)
    leak = [s for s in c2.free_symbols if str(s) in {f"k{t}" for t in range(1, T - 1)}]
    return c2, leak
if __name__ == "__main__":
    T = int(sys.argv[1])
    E0s = {"uE1,PX0": (("u", "E1"), ("PX", 0, 1)), "X0,KX0": (("X", 0, 1), ("KX", 0, 1))}
    ELs = {"X,PX": (("X", T - 1, 1), ("PX", T - 1, 1)), "KX,PX": (("KX", T - 1, 1), ("PX", T - 1, 1))}
    sig = sigma(T)
    for (n0, E0), (nL, EL) in itertools.product(E0s.items(), ELs.items()):
        for kinds in itertools.product(["X", "KX", "PX"], repeat=T - 2):
            c, leak = coef_xi(T, E0, kinds, EL, sig)
            print(n0, kinds, nL, "leak" if leak else "", str(c)[:200])
