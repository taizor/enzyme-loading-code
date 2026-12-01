"""Search for the nonnegativity certificates of the hull vertex values of Theorem 18 (writes certificates/theorem18.json).

This is the generating side: it may search.  review/verifiers/verify_theorem18.py checks every certificate without
searching and without this file.

Base inequalities, valid for all n, m >= 1 (N = n - 1, M = m - 1 >= 0) at every W >= W_c = max(a, W_rr):
  G_t:  t = W - a >= 0                      (a = m(n + 2) - 1; definition of W_c)
  G_s:  s = W - w0 >= 0, w0 = (n - 1)(m + 1) (c_rr(w0) < 0, so w0 lies below the largest root W_rr <= W_c)
  G_c:  c_rr(W) >= 0                        (c_rr = W^2 - (n-1)(m+2)W - (2n-1)(m+1) is monic and W >= W_rr)
Certificate kinds for a vertex value g (W written through the generator's variable):
  T: g = sigma(t, N, M)                     sigma with nonnegative coefficients
  S: g = sigma(s, N, M)
  C: g = u(s, N, M) * c_rr + v(s, N, M)     u, v with nonnegative coefficients
"""
import itertools, json, os, sys
import sympy as sp

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import motif18 as M18

n, m, W, t, s, N, Mv = sp.symbols('n m W t s N M')
a = m * (n + 2) - 1; w0 = (n - 1) * (m + 1); crr = W ** 2 - (n - 1) * (m + 2) * W - (2 * n - 1) * (m + 1)
BOX = {'a': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1)}
sub = {n: N + 1, m: Mv + 1}


def nn(e, *g):
    return all(c >= 0 for c in sp.Poly(sp.expand(e), *g, N, Mv).coeffs())


def main():
    vals = {}
    for pat in M18.patterns():
        f = M18.coefficient(pat)
        if f == 0:
            continue
        xs = sorted(f.free_symbols - {W}, key=str)
        rng = [BOX[x.name[0]] if x != M18.kappa else (0, n) for x in xs]
        for v in itertools.product(*rng):
            vals.setdefault(sp.expand(f.subs(dict(zip(xs, v)))), None)
    certs = []
    for k, g in enumerate(sorted(vals, key=sp.srepr)):
        gt = sp.expand(g.subs(W, a + t).subs(sub))
        if nn(gt, t):
            c = {'kind': 'T', 'sigma': str(gt), 'boundary_W_eq_a': str(sp.factor(sp.expand(g.subs(W, a))))}
        else:
            gs = sp.expand(g.subs(W, w0 + s).subs(sub))
            if nn(gs, s):
                c = {'kind': 'S', 'sigma': str(gs)}
            else:
                u, v = sp.div(sp.Poly(g, W), sp.Poly(crr, W))
                us = sp.expand(u.as_expr().subs(W, w0 + s).subs(sub)); vv = sp.expand(v.as_expr().subs(W, w0 + s).subs(sub))
                if not (nn(us, s) and nn(vv, s)):
                    sys.exit(f'no certificate found for {g}')
                c = {'kind': 'C', 'u': str(us), 'v': str(vv), 'u_in_W': str(u.as_expr()), 'v_in_W': str(v.as_expr())}
        c['target'] = str(g); c['id'] = f'T18-V{k:03d}'
        certs.append(c)
    doc = {'theorem': 'Theorem 18 (main text), safe side, step 4', 'variables': 'n = N + 1, m = M + 1; t = W - a; s = W - w0',
           'base_inequalities': {'G_t': 'W - a >= 0', 'G_s': 'W - (n-1)(m+1) >= 0', 'G_c': 'c_rr(W) >= 0'},
           'domain': 'integers n, m >= 1 and every real W >= max(a, W_rr)', 'certificates': certs}
    os.makedirs(os.path.join(HERE, 'certificates'), exist_ok=True)
    json.dump(doc, open(os.path.join(HERE, 'certificates', 'theorem18.json'), 'w'), indent=1)
    # research data for the compression of proofs (priority 7): patterns, formulas, critical equalities
    pats = []
    for pat in M18.patterns():
        f = M18.coefficient(pat)
        pats.append({'u_exponents(E1,P,K)': list(pat[0]), 'labelled(type,exponent)': [list(x) for x in pat[1]],
                     'formula': str(f) if f != 0 else '0'})
    crit = []
    for c in certs:
        g = sp.sympify(c['target'], locals={'n': n, 'm': m, 'W': W})
        e = {'id': c['id'], 'target': c['target'], 'kind': c['kind'],
             'zero_at_W_eq_a_for_all_sizes': sp.expand(g.subs(W, a)) == 0,
             'divisible_by_c_rr': sp.rem(sp.Poly(g, W), sp.Poly(crr, W)).is_zero,
             'value_at_W_eq_a': str(sp.factor(sp.expand(g.subs(W, a))))}
        crit.append(e)
    os.makedirs(os.path.join(HERE, 'research'), exist_ok=True)
    json.dump({'about': 'Theorem 18: the 846 monomial patterns (classes of labelled monomials under relabelling of species of one type) '
                        'with their formulas; symmetries: a common shift of the upstream positions (a, p, q, kappa) and of the downstream '
                        'positions (b, g, h) leaves every formula unchanged, and every formula is affine in each position.',
               'patterns': pats, 'vertex_values': crit},
              open(os.path.join(HERE, 'research', 'theorem18_structure.json'), 'w'), indent=1)
    print('critical: zero at W = a for all sizes:', sum(e['zero_at_W_eq_a_for_all_sizes'] for e in crit),
          '; divisible by c_rr:', sum(e['divisible_by_c_rr'] for e in crit))
    kinds = {}
    for c in certs:
        kinds[c['kind']] = kinds.get(c['kind'], 0) + 1
    print(f'{len(certs)} vertex values; certificates {kinds}')


if __name__ == '__main__':
    main()
