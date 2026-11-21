"""Conjectured closed forms for K and P on every tier (fit from T = 2..6):  Q_i(W) = (W+1)^2 - beta_i (W+2) + delta_i.
For i <= L-1:  Pi_i = prod_{u<i}(n_u+1), M_i = prod_{i<u<=L-1}(n_u+1), P_k = prod_{u>=k}(n_u+1),
  d_0 = 0, d_{i+1} = (n_i+1) d_i + (-1)^i,  c_i = Pi_i - d_i,
  beta_i = n_i (c_i M_i (n_L + 2) + 2 d_i P_{i+1}) + sum_{i<j<=L-1} n_j (P_{j+1} if j = L-1 mod 2 else M_j),
  delta_i = (2 n_i Pi_i + 1) M_i - 1."""
import sympy as sp
def rule_forms(ns):
    T = len(ns); L = T - 1; one = sp.Integer(1)
    P = lambda k: sp.Mul(*[ns[u] + 1 for u in range(k, T)]) if k <= L else one
    M = lambda i: sp.Mul(*[ns[u] + 1 for u in range(i + 1, L)]) if i + 1 <= L - 1 else one
    out = []; d = sp.Integer(0); Pi = one
    for i in range(L):
        c = Pi - d
        beta = ns[i] * (c * M(i) * (ns[L] + 2) + 2 * d * P(i + 1)) + sum((ns[j] * (P(j + 1) if (j - (L - 1)) % 2 == 0 else M(j)) for j in range(i + 1, L)), sp.Integer(0))
        delta = (2 * ns[i] * Pi + 1) * M(i) - 1
        out.append((sp.expand(beta), sp.expand(delta)))
        d = (ns[i] + 1) * d + (-1) ** i; Pi = Pi * (ns[i] + 1)
    return out
if __name__ == "__main__":
    W = sp.Symbol("W")
    data = {3: ["W^2-(n0*n1*n2+2*n0*n1+n0*n2+2*n0+n1*n2+n1-2)*W-(2*n0*n1*n2+2*n0*n1+2*n0*n2+2*n0+2*n1*n2+n1-1)",
                "W^2-(n0*n1*n2+2*n0*n1+2*n1*n2+2*n1-2)*W-(2*n0*n1*n2+2*n0*n1+4*n1*n2+2*n1-1)"],
            4: open('ksp_family_T4_Q.txt').read().split('\n'), 5: open('ksp_family_T5_Q.txt').read().split('\n'),
            6: open('ksp_family_T6_Q.txt').read().split('\n')}
    for T, lines in data.items():
        n = sp.symbols(f'n0:{T}'); loc = {f'n{i}': n[i] for i in range(T)}; loc['W'] = W
        have = set(sp.expand(sp.sympify(l.replace('^', '**'), locals=loc)) for l in lines if l.strip())
        pred = [sp.expand((W + 1)**2 - b * (W + 2) + dl) for b, dl in rule_forms(list(n))]
        print(f"T = {T}: tiers 0..L-1 predicted forms found among the computed ones: {[q in have for q in pred]}")
def last_odd(ns):
    """Conjectured last-tier form for odd T (fit from T = 3, 5):
    beta_L = n0 P1 + n_L (2 e + 1) + sum_{even j, 2 <= j <= L-2} n_j P_{j+1},
    e = sum_{odd j <= L-1} n_j prod_{j<u<=L-1}(n_u+1),  delta_L = (n_{L-1}+1) g,
    g = sum_{even j <= L-2} n_j prod_{j<u<=L-2}(n_u+1)."""
    T = len(ns); L = T - 1; one = sp.Integer(1)
    pr = lambda a, b: sp.Mul(*[ns[u] + 1 for u in range(a, b + 1)]) if a <= b else one
    e = sum((ns[j] * pr(j + 1, L - 1) for j in range(1, L) if j % 2 == 1), sp.Integer(0))
    g = sum((ns[j] * pr(j + 1, L - 2) for j in range(0, L - 1) if j % 2 == 0), sp.Integer(0))
    beta = ns[0] * pr(1, L) + ns[L] * (2 * e + 1) + sum((ns[j] * pr(j + 1, L) for j in range(2, L - 1) if j % 2 == 0), sp.Integer(0))
    return sp.expand(beta), sp.expand((ns[L - 1] + 1) * g)
def last_even(ns):
    """Conjectured last-tier forms for even T >= 4 (fit from T = 4, 6).  pr(a,b) = prod_{a<=u<=b}(n_u+1).
    main:  h = n_L (n_{L-1}+1) + 1,  G = sum_{even j <= L-3} n_j pr(j+1, L-2),  e' = sum_{odd j <= L-2} n_j pr(j+1, L-1),
           beta = G h + n_L (2 e' + n_{L-1} + 2),
           g' = sum_{even j <= L-3} n_j pr(j+1, L-3),  f' = 1 + sum_{odd j <= L-4} n_j pr(j+1, L-3),
           delta = (n_{L-2}+1) ((2 n_L + 1) g' + 2 n_L f').
    extra: beta = n0 n1 P_2 + n_L (2 e'' + 1) + sum_{odd j, 3 <= j <= L-2} n_j P_{j+1},
           e'' = n1 pr(2, L-1) + sum_{even j, 2 <= j <= L-1} n_j pr(j+1, L-1),
           delta = (n_{L-1}+1) (n0 n1 pr(2, L-2) + sum_{odd j, 3 <= j <= L-2} n_j pr(j+1, L-2))."""
    T = len(ns); L = T - 1; one = sp.Integer(1); Z0 = sp.Integer(0)
    pr = lambda a, b: sp.Mul(*[ns[u] + 1 for u in range(a, b + 1)]) if a <= b else one
    h = ns[L] * (ns[L - 1] + 1) + 1
    G = sum((ns[j] * pr(j + 1, L - 2) for j in range(0, L - 2) if j % 2 == 0), Z0)
    ep = sum((ns[j] * pr(j + 1, L - 1) for j in range(1, L - 1) if j % 2 == 1), Z0)
    beta = G * h + ns[L] * (2 * ep + ns[L - 1] + 2)
    gp = sum((ns[j] * pr(j + 1, L - 3) for j in range(0, L - 2) if j % 2 == 0), Z0)
    fp = 1 + sum((ns[j] * pr(j + 1, L - 3) for j in range(1, L - 3) if j % 2 == 1), Z0)
    delta = (ns[L - 2] + 1) * ((2 * ns[L] + 1) * gp + 2 * ns[L] * fp)
    epp = ns[1] * pr(2, L - 1) + sum((ns[j] * pr(j + 1, L - 1) for j in range(2, L) if j % 2 == 0), Z0)
    beta2 = ns[0] * ns[1] * pr(2, L) + ns[L] * (2 * epp + 1) + sum((ns[j] * pr(j + 1, L) for j in range(3, L - 1) if j % 2 == 1), Z0)
    delta2 = (ns[L - 1] + 1) * (ns[0] * ns[1] * pr(2, L - 2) + sum((ns[j] * pr(j + 1, L - 2) for j in range(3, L - 1) if j % 2 == 1), Z0))
    return [(sp.expand(beta), sp.expand(delta)), (sp.expand(beta2), sp.expand(delta2))]
def all_forms(ns):
    """All conjectured quadratics Q(W) = (W+1)^2 - beta (W+2) + delta for K and P on every tier (T >= 3)."""
    T = len(ns); L = T - 1
    bd = rule_forms(ns) + ([last_odd(ns)] if T % 2 == 1 else last_even(ns))
    return bd
