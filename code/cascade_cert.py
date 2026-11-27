"""Coefficient certificate: core determinant has the stable sign for every steady state with all enzyme loadings <= 1,
all reversible rates, all flux-sign patterns -- for cascade networks (reuses poscheck.check)."""
import sys, time
import poscheck
from poscheck import check
NETS = {
 "2tier": ([("E1","KKK","KKKp"),("E2","KKKp","KKK"),("KKKp","KK","KKp"),("KKKp","KKp","KKpp"),("P2","KKpp","KKp"),("P2","KKp","KK")],
           [0, 0, 1, 2, 2, 1]),
 "ss": ([("E1","A","Ap"),("E2","Ap","A"),("Ap","B","Bp"),("P2","Bp","B")], [0, 0, 1, 1]),
}
name = sys.argv[1]; poscheck.INVK = int(sys.argv[2]) if len(sys.argv) > 2 else 1
conv, rung = NETS[name]
t0 = time.time()
res, nt = check(conv, rung, "loading")
ok = all(neg == 0 for _, neg in res.values())
print(f"{name}: core-det terms {nt}; loading <= 1/{poscheck.INVK}: {'CERTIFIED for every flux-sign pattern' if ok else 'not certified'} ({time.time()-t0:.0f}s)")
