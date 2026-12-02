"""C5 (v2.7): the domain conditions of Propositions S122-S124 (Bj1x, BL1x; and B0x of the archive's check) against the
rule forms of Theorem 25, implemented from the statements of the paper (nothing under code/ is read).

Theorem 25, tiers i <= L - 1 (L = T - 1): pr(a, b) = prod_{a<=u<=b} (n_u + 1), P_k = pr(k, L), Pi_i = pr(0, i-1),
M_i = pr(i+1, L-1), d_0 = 0, d_{i+1} = (n_i + 1) d_i + (-1)^i, c_i = Pi_i - d_i,
beta_i = n_i (c_i M_i (n_L + 2) + 2 d_i P_{i+1}) + sum_{i<j<=L-1} n_j (P_{j+1} if j = L-1 mod 2 else M_j),
delta_i = (2 n_i Pi_i + 1) M_i - 1, and Q_i(W) = (W + 1)^2 - beta_i (W + 2) + delta_i; W_i its largest root.
"""


def pr(ns, a, b):
    r = 1
    for u in range(a, b + 1):
        r *= ns[u] + 1
    return r


def rule(ns):
    """[(beta_i, delta_i)] for i = 0..L-1, from the statement of Theorem 25"""
    T = len(ns); L = T - 1
    out = []; d = 0
    for i in range(L):
        Pi, M, c = pr(ns, 0, i - 1), pr(ns, i + 1, L - 1), None
        c = Pi - d
        S = sum(ns[j] * (pr(ns, j + 1, L) if (j - (L - 1)) % 2 == 0 else pr(ns, j + 1, L - 1)) for j in range(i + 1, L))
        beta = ns[i] * (c * M * (ns[L] + 2) + 2 * d * pr(ns, i + 1, L)) + S
        delta = (2 * ns[i] * Pi + 1) * M - 1
        out.append((beta, delta))
        d = (ns[i] + 1) * d + (-1) ** i
    return out


def d_seq(ns, k):
    d = 0
    for i in range(k):
        d = (ns[i] + 1) * d + (-1) ** i
    return d


def Xhat(ns, k):
    """X^_k = Pi_k + sum_{odd s < k} n_s pr(s+1, k-1); Z^_k = sum_{even s < k} n_s pr(s+1, k-1)"""
    return pr(ns, 0, k - 1) + sum(ns[s] * pr(ns, s + 1, k - 1) for s in range(k) if s % 2 == 1)


def Zhat(ns, k):
    return sum(ns[s] * pr(ns, s + 1, k - 1) for s in range(k) if s % 2 == 0)


def bound_Bj1x(ns, j):
    """Proposition S122: W + 1 >= n_{j+1} P'' (X_j (n_L + 1) + Z_j + n_L + 1 - n_L [j odd]) + s'"""
    T = len(ns); L = T - 1
    a, c, n1 = ns[j], ns[L], ns[j + 1]
    P2 = pr(ns, j + 2, L - 1)                                             # P''
    Xp = (ns[0] + 1) * pr(ns, 1, j - 1) + sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(1, j) if s % 2 == 1)   # X'
    Zp = ns[0] * pr(ns, 1, j - 1) + sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(2, j) if s % 2 == 0)        # Z'
    Xj = (a + 1) * Xp + (j % 2) * a
    Zj = (a + 1) * Zp + (1 - j % 2) * a
    p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 1)
    e1 = p - n1 * P2
    q = P2 - 1 - e1
    s = (c + 1) * q + e1 if (j % 2 == 0) != (T % 2 == 1) else q + (c + 1) * e1
    return n1 * P2 * (Xj * (c + 1) + Zj + c + 1 - c * (j % 2)) + s


def bound_BL1x(ns, j):
    """Proposition S123: W + 1 >= m (X_{L-2} (n_L + 1) + Z_{L-2} + n_L + 1 - n_L [T even]), m = n_{L-1}, with X_{L-2}
    from the parametrization of the alternating word S_1 on tiers j+1..L-2 and Z_{L-2} = 2 Pi_{L-1} - 1 - X_{L-2}"""
    T = len(ns); L = T - 1
    a, c, m = ns[j], ns[L], ns[L - 1]
    P1 = pr(ns, j + 1, L - 2)
    p1 = sum(ns[j + k] * pr(ns, j + k + 1, L - 2) for k in range(1, L - 1 - j) if k % 2 == 1)
    q1 = P1 - 1 - p1
    Xp = Xhat(ns, j)
    X = Xp * (a + 1) * P1 + (j % 2) * (a * P1 + q1) + (1 - j % 2) * p1
    Z = 2 * pr(ns, 0, L - 2) - 1 - X
    return m * (X * (c + 1) + Z + c + 1 - c * (1 - T % 2)), X


def bound_B0x(ns, j):
    """the tier-0 domain checked by the archive (code/ksp_d1b_domcheck.py; not used in the text)"""
    T = len(ns); L = T - 1
    a, c = ns[j], ns[L]
    P = pr(ns, j + 1, L - 1)
    p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 1); q = P - 1 - p
    S0 = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(1, j) if s % 2 == 1)
    S1 = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(2, j) if s % 2 == 0)
    jo = j % 2; je = 1 - jo
    p0 = S0 * (a + 1) * P + jo * a * P + (p if je else q)
    q0 = S1 * (a + 1) * P + je * a * P + (q if je else p)
    suf = (c + 1) * p0 + q0 if T % 2 == 1 else p0 + (c + 1) * q0
    return ns[0] * pr(ns, 1, L - 1) * (c + 2) + suf
