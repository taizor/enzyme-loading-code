"""Bond dimension of the chain coefficients: is f(middle letters) = L * prod_t A_{letter_t} * R with tier-independent
matrices?  Letters = (kind in {X,KX,PX}, xi-degree in {0,1}); f(word) = coefficient of the xi-monomial in the chain
coefficient with those middle kinds.  Hankel H[u, v] = f(u v) over words u, v of length <= LMAX, with all end
variables and W replaced by random integers (exact rational rank).  Usage: python3 chain_hankel.py LMAX E0 EL"""
import sys, itertools, random, pickle, os, sympy as sp, symengine as se
from chain_xi import coef_xi, sigma
LMAX = int(sys.argv[1]); E0n = sys.argv[2]; ELn = sys.argv[3]
KINDS = ["X", "KX", "PX"]; LET = [(k, e) for k in KINDS for e in (0, 1)]
def ends(T):
    E0s = {"uPX": (("u", "E1"), ("PX", 0, 1)), "XKX": (("X", 0, 1), ("KX", 0, 1)), "uX": (("u", "E1"), ("X", 0, 1)),
           "uKX": (("u", "E1"), ("KX", 0, 1)), "XPX": (("X", 0, 1), ("PX", 0, 1)), "KXPX": (("KX", 0, 1), ("PX", 0, 1))}
    ELs = {"XPX": (("X", T - 1, 1), ("PX", T - 1, 1)), "KXPX": (("KX", T - 1, 1), ("PX", T - 1, 1)),
           "XKX": (("X", T - 1, 1), ("KX", T - 1, 1))}
    return E0s[E0n], ELs[ELn]
random.seed(5)
VAL = {}
def val(name):
    if name not in VAL: VAL[name] = sp.Integer(random.randint(-9, 9)) if name != "W" else sp.Integer(random.randint(2, 30))
    return VAL[name]
CK = f"chain_hankel_{E0n}_{ELn}.pkl"
cache = pickle.load(open(CK, "rb")) if os.path.exists(CK) else {}
def poly_for(kinds):
    if kinds in cache: return cache[kinds]
    T = len(kinds) + 2; E0, EL = ends(T)
    c, leak = coef_xi(T, E0, kinds, EL, sigma(T)); assert not leak
    # rename last-tier position symbols generically (tier index T-1 -> 'L') so the end values match across T
    s = str(c)
    for sym in sorted(c.free_symbols, key=lambda z: -len(str(z))):
        st = str(sym)
        if st[0] in "xpq" and st.split("_")[0][1:] == str(T - 1): s = s.replace(st, st[0] + "L_" + st.split("_")[1])
    e = sp.expand(sp.sympify(s))
    cache[kinds] = e; pickle.dump(cache, open(CK, "wb")); return e
def f(word):
    kinds = tuple(k for k, _ in word); e = poly_for(kinds)
    xis = [sp.Symbol(f"xi{t}") for t in range(1, len(word) + 1)]
    P = sp.Poly(e, *xis) if xis else None
    if P is None:
        val_e = e
    else:
        val_e = P.coeff_monomial(tuple(d for _, d in word))
    return val_e.subs({s: val(str(s)) for s in val_e.free_symbols})
words = [w for L in range(LMAX + 1) for w in itertools.product(LET, repeat=L)]
H = sp.Matrix(len(words), len(words), lambda i, j: f(words[i] + words[j]))
print(f"E0 = {E0n}, EL = {ELn}, words <= {LMAX}: Hankel {H.shape}, rank {H.rank()}")
for L in range(LMAX + 1):
    rows = [i for i, w in enumerate(words) if len(w) <= L]
    print(f"   rows/cols with length <= {L}: rank {H.extract(rows, rows).rank()}")
