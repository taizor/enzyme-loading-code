"""Leftovers of casc_sub_safe.py: factor g over Z (flint) and settle every W-factor separately: s_i f_i has nonnegative
coefficients at W = K_w'(sub) + t for some sub-path word (s_i = +-1).  Then g = c prod s_i^e_i prod (s_i f_i)^e_i has the
sign of c prod s_i^e_i above the largest of those sub-path forms; this sign must be +.  Usage: casc_sub_safe_rest.py T rest.pkl"""
import sys, pickle, flint
T = int(sys.argv[1]); RP = sys.argv[2]; sys.argv = [sys.argv[0], str(T), "/dev/null", "/dev/null", "1"]
rest = pickle.load(open(RP, "rb"))
src = open("casc_sub_safe.py").read().split("if __name__")[0].replace('F = pickle.load(open(sys.argv[2], "rb"))["formulas"]; ', "")
exec(src)
import sympy as sp
from casc_grammar2 import ev
ctxn = flint.fmpz_mpoly_ctx.get(tuple(f"n{i}" for i in range(T)) + ("W",), "lex"); GN = ctxn.gens()
ENVN = {f"n{i}": GN[i] for i in range(T)}; ENVN["W"] = GN[T]

# reversed roots R_L of even sub-paths: Q_L(W) = W^2 - B W + A0 with B = K_rev + n_a - 1, A0 = K_rev (n_a - 1) - C
QS = []
for a in range(T):
    for b in range(a, T):
        L = b - a + 1
        if L == T or L % 2: continue
        ns = list(N[a:b + 1]); Kr = sp.expand(ev(("d", "m") + ("g", "m") * ((L - 2) // 2), ns)); C = ns[0] ** 2 * sp.prod([x + 1 for x in ns[1:]])
        B = sp.expand(Kr + ns[0] - 1); A0 = sp.expand(Kr * (ns[0] - 1) - C)
        tof = lambda e: (lambda q: q if isinstance(q, flint.fmpz_mpoly) else q + 0 * GW[0])(eval(str(e).replace("^", "**"), {}, dict(NSW)))
        QS.append((a, b, tof(B), tof(A0), tof(Kr)))
W_ = GW[T]
def nn(q): return all(x >= 0 for x in q.coeffs())
def coeffs_w(f):
    d = {}
    for e, c in f.to_dict().items(): d.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    return {k: ctxw.from_dict(v) for k, v in d.items()}
def below_R(f):
    """f (in n, W) is >= 0 for W >= R_L of some even sub-path."""
    g = eval(str(f).replace("^", "**"), {}, dict(NSW)); cw = coeffs_w(g); dg = max(cw)
    for a, b, B, A0, Kr in QS:
        if dg == 1:
            al, be = cw[1], -cw.get(0, 0 * W_)            # f = al W - be, root be/al
            if nn(al) and nn(-(be * be - B * al * be + A0 * al * al)): return True
        if dg == 2 and cw[2].is_constant() and int(cw[2].coeffs()[0]) > 0:
            c2 = int(cw[2].coeffs()[0]); r = g - c2 * (W_ * W_ - B * W_ + A0)   # linear in W
            rr = r.compose(*(list(GW[:T]) + [Kr + GW[T]]))                       # at W = K_rev + w'
            if nn(rr): return True
    return False
ok = 0; bad = []
for k in rest:
    p = eval(k, {}, dict(ENVN)); c, fac = p.factor(); sign = 1 if c > 0 else -1; good = True
    for f, e in fac:
        if f.degrees()[T] == 0:
            # W-free factor: must have constant sign; test f and -f for nonneg coefficients in m
            for s in (1, -1):
                q = eval(str(s * f).replace("^", "**"), {}, dict(NSW))
                q = q + 0 * GW[0] if not isinstance(q, flint.fmpz_mpoly) else q
                if all(x >= 0 for x in q.coeffs()) and q != 0: sign *= s ** e; break
            else: good = False
            continue
        for s in (1, -1):
            if work(str(s * f).replace("^", "**"))[1] is not None or below_R(s * f): sign *= s ** e; break
        else: good = False
    if good and sign > 0: ok += 1
    else: bad.append(k)
print(f"T = {T}: {len(rest)} leftovers; settled factorwise {ok}; still open {len(bad)}")
for k in bad[:5]: print("   ", k[:200])
pickle.dump(bad, open(f"casc_T{T}_subsafe_open.pkl", "wb"))
