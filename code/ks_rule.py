"""Conjectured thresholds for K on every tier of a T-tier path (rule found Nov 6):
 P_k = prod_{j>=k}(n_j+1); B_{-1} = 0, B_t = (n_t+1)B_{t-1} + c_t n_t (c_t = 2 odd t, 1 even t); L = T - 1;
 A_i = sum_{j>i, j = L-1 mod 2} n_j P_{j+1}.
 odd T:  K_i = n_i (B_{i-1} + 1 + [i odd]) P_{i+1} + A_i - 1.
 even T: odd i: K_i = n_i (B_{i-1} + 2) P_{i+1} + A_i - 1;  even i: largest root of
         (W + 1)(W - n_i((B_{i-1} + 1) P_{i+1} + 1) - A_i + 1) + n_i A_i."""
import math
def forms(ns, exact=False):
    T = len(ns); L = T - 1
    P = lambda k: math.prod(ns[m] + 1 for m in range(k, T))
    B = {-1: 0}
    for t in range(T): B[t] = (ns[t] + 1) * B[t - 1] + (2 if t % 2 else 1) * ns[t] if t > 0 else ns[0]
    out = []
    for i in range(T):
        A = sum(ns[j] * P(j + 1) for j in range(i + 1, T) if (j - (L - 1)) % 2 == 0)
        if T % 2 == 1: out.append(ns[i] * (B[i - 1] + 1 + (i % 2)) * P(i + 1) + A - 1)
        elif i % 2 == 1: out.append(ns[i] * (B[i - 1] + 2) * P(i + 1) + A - 1)
        else:
            Kp = ns[i] * ((B[i - 1] + 1) * P(i + 1) + 1) + A - 1      # (W+1)(W-Kp) + n_i A = 0
            b = Kp - 1; c = Kp - ns[i] * A                               # W^2 - (Kp-1) W - (Kp - n_i A) = 0
            out.append((b + math.sqrt(b * b + 4 * c)) / 2)
    return out
