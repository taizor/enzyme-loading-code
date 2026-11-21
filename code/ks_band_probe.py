"""Threshold band: sufficient condition S for the transition (B+,O-) --P1/keep at tier t--> in phase.
 a <= X^2/((X-n0) Q) with Q = (n+1) Q', Q' = prod_{u>t}(n_u+1) >= 2  (from the scaled invariant and F_B = K_0 <= W).
 Need a * D <= n,  D = n X/(X-n) - (n+1)(X-n0)/X.   Constraints: X >= n(n+1), n0(n0+1), n(n0+1)Q', n0(n+1)Q'."""
import math
worst = (0, None)
for n0 in range(1, 150):
    for n in range(1, 400):
        for Qp in (2, 3, 4, 6, 8, 16):
            lo = max(n*(n+1), n0*(n0+1), n*(n0+1)*Qp, n0*(n+1)*Qp)
            # C1 fails iff X < r
            A = (n+1)*(n0+n); r = (A + math.sqrt(A*A - 4*(n+1)*n*n0)) / 2
            if lo >= r: continue
            for k in range(41):
                X = lo + (r - lo) * k / 40
                D = n*X/(X-n) - (n+1)*(X-n0)/X
                lhs = X*X/((X-n0)*(n+1)*Qp) * D / n
                if lhs > worst[0]: worst = (lhs, (n0, n, Qp, X))
print("max a*D/n over the band:", worst)
