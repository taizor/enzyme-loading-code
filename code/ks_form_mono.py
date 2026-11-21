"""Sub-path monotonicity of the forms (symbolic, per T): removing the first or the last tier does not raise the form at
the same physical tier:  K_i(sub) <= K_j(full).  Linear forms compared directly; a quadratic form (even T, even i, largest
root of W^2 - (Kp - 1) W - (Kp - n_i A_i)) is replaced by its upper bound Kp when it is on the left and by its lower bound
Kp - 1 (valid when Kp - n_i A_i >= 0, also checked) when it is on the right.  Nonnegative coefficients after n_t = 1 + m_t.
Usage: ks_form_mono.py Tmax"""
import sys, sympy as sp
def forms_sym(ns):
    T = len(ns); L = T - 1; P = lambda k: sp.Mul(*[ns[q] + 1 for q in range(k, T)]); B = {-1: 0}
    for t in range(T): B[t] = (ns[t] + 1) * B[t - 1] + (2 if t % 2 else 1) * ns[t] if t > 0 else ns[0]
    out = []
    for i in range(T):
        A = sum((ns[j] * P(j + 1) for j in range(i + 1, T) if (j - (L - 1)) % 2 == 0), sp.Integer(0))
        if T % 2 == 1: out.append(("lin", sp.expand(ns[i] * (B[i - 1] + 1 + i % 2) * P(i + 1) + A - 1), None))
        elif i % 2 == 1: out.append(("lin", sp.expand(ns[i] * (B[i - 1] + 2) * P(i + 1) + A - 1), None))
        else:
            Kp = sp.expand(ns[i] * ((B[i - 1] + 1) * P(i + 1) + 1) + A - 1); out.append(("quad", Kp, sp.expand(Kp - ns[i] * A)))
    return out
def nonneg(p, ms, sub):
    q = sp.expand(p.subs(sub))
    return q == 0 or (q.is_number and q >= 0) or all(c >= 0 for c in sp.Poly(q, *ms).coeffs())
Tmax = int(sys.argv[1]); bad = []
for T in range(3, Tmax + 1):
    ns = sp.symbols(f"n0:{T}"); ms = sp.symbols(f"m0:{T}"); sub = {ns[k]: 1 + ms[k] for k in range(T)}
    F = forms_sym(list(ns))
    for kind, Kp, c in F:
        if kind == "quad" and not nonneg(c, ms, sub): bad.append((T, "c<0"))
    for side in ("first", "last"):
        S = list(ns[1:]) if side == "first" else list(ns[:-1]); Fs = forms_sym(S)
        for i, (k1, Ks, cs) in enumerate(Fs):
            j = i + 1 if side == "first" else i; k2, Kf, cf = F[j]
            left = Ks                       # quad on the left: root <= Kp
            right = Kf if k2 == "lin" else Kf - 1
            if not nonneg(right - left, ms, sub): bad.append((T, side, i, k1, k2))
    print(f"T = {T}: open so far {len(bad)}", bad[-5:], flush=True)
