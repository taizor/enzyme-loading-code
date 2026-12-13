#!/usr/bin/env python3
"""v2.30 audit: Table 1 of the main text (Proposition 15) against the closed forms of Theorems 13 and 14.

a = n_down (n_up + 2) - 1 (Theorem 13), W_rev = largest root of W^2 - 3(n_up - 1) W - 2(2 n_up - 1) (Theorem 14),
lambda*_forward = 1/a, lambda*_all = 1/max(a, W_rev). Also the crossover numbers quoted in Section 4.4.
The table is transcribed by hand from the main text (no code of code/ is used). Exact arithmetic (sympy).
Negative tests: --damage [lambda|a|drop|empty] changes the transcribed table and must make the check fail (exit 1);
v2.31: fail-closed also on a missing row or an empty table (6 rows expected)."""
import sys
import sympy as sp

W = sp.Symbol('W', positive=True)
# (n_up, n_down): (a, W_rev, lambda* forward, lambda* all) as printed in Table 1
TABLE = {(1, 1): (2, sp.sqrt(2), sp.Rational(1, 2), sp.Rational(1, 2)),
         (1, 2): (5, sp.sqrt(2), sp.Rational(1, 5), sp.Rational(1, 5)),
         (1, 3): (8, sp.sqrt(2), sp.Rational(1, 8), sp.Rational(1, 8)),
         (2, 1): (3, (3 + sp.sqrt(33)) / 2, sp.Rational(1, 3), (sp.sqrt(33) - 3) / 12),
         (2, 2): (7, (3 + sp.sqrt(33)) / 2, sp.Rational(1, 7), sp.Rational(1, 7)),
         (3, 1): (4, 3 + sp.sqrt(19), sp.Rational(1, 4), 1 / (3 + sp.sqrt(19)))}
DECIMALS = {(2, 1): ('0.2287', 4), (3, 1): ('0.1359', 4)}   # "≈" values of the table


def a_of(n, m):
    return m * (n + 2) - 1


def wrev_of(n):
    c = W**2 - 3 * (n - 1) * W - 2 * (2 * n - 1)
    return max(sp.solve(c, W), key=lambda r: float(r)), c


def main(damage=None):
    table = dict(TABLE)
    if damage in ('lambda', True):
        k = (2, 1); v = list(table[k]); v[3] = sp.Rational(1, 4); table[k] = tuple(v)   # wrong lambda*_all
    elif damage == 'a':
        k = (2, 2); v = list(table[k]); v[0] = 6; table[k] = tuple(v)                   # wrong a
    elif damage == 'drop':
        table.pop((3, 1))                                                                 # a row missing
    elif damage == 'empty':
        table = {}
    bad = 0
    if len(table) != 6:
        print(f'FAIL: {len(table)} rows of Table 1 checked, 6 expected'); bad += 1
    for (n, m), (a, wr, lf, la) in table.items():
        a0 = a_of(n, m); w0, c = wrev_of(n)
        ok = [a == a0, sp.simplify(wr - w0) == 0, sp.simplify(lf - sp.Rational(1, a0)) == 0,
              sp.simplify(la - 1 / sp.Max(a0, w0)) == 0]
        if (n, m) in DECIMALS:
            s, d = DECIMALS[(n, m)]; ok.append(f'{float(la):.{d}f}' == s)
        print(f'({n},{m}) a={a0} W_rev={w0} c={sp.expand(c)} lambda*_all=1/{sp.Max(a0, w0)} checks={ok}')
        bad += not all(ok)
    # crossover (Section 4.4): dual downstream, n_up = 4: a = 11 > W_rev; n_up = 5: a = 13 < W_rev = 13.348 (3 decimals)
    for n, rel in ((4, '>'), (5, '<')):
        a0 = a_of(n, 2); w0, _ = wrev_of(n)
        ok = (a0 > w0) if rel == '>' else (a0 < w0)
        print(f'crossover n_up={n}, n_down=2: a={a0} {rel} W_rev={float(w0):.3f}: {ok}'); bad += not ok
    ok = f'{float(wrev_of(4)[0]):.2f}' == '10.35' and f'{float(wrev_of(5)[0]):.3f}' == '13.348'
    print('quoted decimals 10.35 and 13.348:', ok); bad += not ok
    print('TABLE1-THRESHOLDS:', 'PASS' if bad == 0 else f'FAIL ({bad})')
    return bad == 0


if __name__ == '__main__':
    sys.exit(0 if main(sys.argv[sys.argv.index('--damage') + 1] if '--damage' in sys.argv and len(sys.argv) > sys.argv.index('--damage') + 1 else ('lambda' if '--damage' in sys.argv else None)) else 1)
