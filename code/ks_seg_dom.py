"""SEGMENT DOMINATION (symbolic, T-free): the start rows and end columns of the cut letters (middle letters 0, 27-77) are
dominated by the first-letter rows and last-letter columns, so a segment (u, v) is certified by the certificate of the
sub-path n_u..n_v (except the zero-length tails, see below).
 R1 rows without K: y = ae/af in [-n rho, n]  (D_0 of the first letters);
 R2 rows with K:    y in [-max(1, (n-1) rho), n+1]  (E_0 as enlarged in the certificate), and in Y_0 = [-n rho, n+1];
 R3 rows with K: (|ad|/ac, af/ac, |ae|/ac) <= componentwise the triple of SOME first K-row (same n, all W >= 2n-1);
 C1 columns with f/e entries: fb + eb y >= 0 at y = -(W+1)/(n+1) and y = (W-n+1)/n  (the dead requirement interval);
 C2 pure f/e columns: fb + eb y >= 0 at y = -(W+1)/n and (W-n+1)/n  (the entered requirement of last letters 3, 4);
 C3 columns with cb > 0: each of |db|/cb, |eb|/cb, |fb|/cb <= the same ratio of SOME last column.
All by nonnegative coefficients after W = 2n-1+s, n = 1+m (with the n = 1 case separately when a factor n-1 appears)."""
import sympy as sp
from ks_safe_seg import FIRST_ROWS, MID_ROWS, LAST_COLS, MID_COLS, W, n
s_, m_ = sp.symbols("s m", nonnegative=True)
rho = (W + 1) / (W - n + 1)
def nn(expr):
    """expr >= 0 on W >= 2n-1, n >= 1 (n = 1 + m), by coefficients of numerator and denominator (same sign)."""
    a, b = sp.fraction(sp.together(sp.sympify(expr)))
    def pos(p, sign):
        q = sp.expand(sign * p.subs(W, 2 * n - 1 + s_).subs(n, 1 + m_))
        return q == 0 or (q.is_number and q >= 0) or (not q.is_number and all(c >= 0 for c in sp.Poly(q, s_, m_).coeffs()))
    return (pos(a, 1) and pos(b, 1)) or (pos(a, -1) and pos(b, -1)) or a == 0
def absx(e):
    e = sp.sympify(e)
    if e == 0: return e
    if nn(e): return e
    if nn(-e): return -e
    return None
def nn_split(expr):
    """allow the n = 1 case separately (factors like n - 1)."""
    if nn(expr): return True
    e1 = sp.sympify(expr).subs(n, 1); e2 = sp.sympify(expr).subs(n, 2 + m_)
    a, b = sp.fraction(sp.together(e1))
    ok1 = all(c >= 0 for c in sp.Poly(sp.expand(a.subs(W, 1 + s_) * b.subs(W, 1 + s_)), s_).coeffs()) if (a * b).has(W) else (a * b) >= 0
    a2, b2 = sp.fraction(sp.together(e2)); q = sp.expand((a2 * b2).subs(W, 3 + 2 * m_ + s_))
    ok2 = q == 0 or all(c >= 0 for c in sp.Poly(q, s_, m_).coeffs())
    return bool(ok1) and ok2
out = []
FK = [r for r in FIRST_ROWS if r.get('c', 0) != 0 or r.get('d', 0) != 0]
def triple(r):
    fc = r['c']; return [absx(r.get(k, 0)) / fc if absx(r.get(k, 0)) is not None else None for k in ('d', 'f', 'e')]
FT = [triple(r) for r in FK]
for r in MID_ROWS:
    ff, fe = r.get('f', 0), r.get('e', 0); hasK = r.get('c', 0) != 0 or r.get('d', 0) != 0
    if hasK and r.get('c', 0) == 0: out.append(("K row without c", r)); continue
    if ff != 0:
        y = fe / ff
        if not hasK:
            if not (nn_split(y + n * rho) and nn_split(n - y)): out.append(("R1", r))
        else:
            if not ((nn_split(y + (n - 1) * rho) or nn_split(y + 1)) and nn_split(n + 1 - y) and nn_split(y + n * rho)): out.append(("R2", r))
    if hasK:
        t = triple(r)
        if None in t: out.append(("R3 sign", r)); continue
        if not any(all(ft[k] is not None and nn_split(ft[k] - t[k]) for k in range(3)) for ft in FT): out.append(("R3", r))
LC_ratios = {k: [absx(c.get(k, 0)) / c['c'] for c in LAST_COLS if c.get('c', 0) != 0 and absx(c.get(k, 0)) is not None] for k in ('d', 'e', 'f')}
for c in MID_COLS:
    fb, eb, db, cb = (c.get(k, 0) for k in "fedc")
    if fb != 0 or eb != 0:
        if not (nn_split(fb - eb * (W + 1) / (n + 1)) and nn_split(fb + eb * (W - n + 1) / n)): out.append(("C1", c))
        if cb == 0 and db == 0 and not (nn_split(fb - eb * (W + 1) / n) and nn_split(fb + eb * (W - n + 1) / n)): out.append(("C2", c))
    if cb != 0:
        for k in ('d', 'e', 'f'):
            v = absx(c.get(k, 0))
            if v is None: out.append(("C3 sign", k, c)); continue
            if not any(nn_split(x - v / cb) for x in LC_ratios[k]): out.append(("C3", k, c))
print(f"rows {len(MID_ROWS)}, columns {len(MID_COLS)}; open:")
for o in out: print("  ", o)
