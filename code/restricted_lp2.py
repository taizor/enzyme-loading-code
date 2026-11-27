"""Like restricted_lp.py but with a COMBINATORIAL superset of the restricted support: Hall conditions + law feasibility
(some Cauchy-Binet column choice has independent law vectors).  If the LP is feasible, the target is a strict vertex of
every Newton polytope containing only such monomials -- no exact coefficient needed.  Usage: restricted_lp2.py T"""
import sys, itertools, collections, time
import numpy as np
from scipy.optimize import linprog
T = int(sys.argv[1]); sys.argv = sys.argv[:2]
import unsafe_superset as U
from casc_univ import law_feasible
D = U.D; t0 = time.time()
for word, M in U.MECH.items():
    tgt = U.tgt_of(M)
    caps = [1 if (v[0] in ("u", "X")) else 2 for v in tgt]
    comp = []
    for c in itertools.product(*[range(k + 1) for k in caps]):
        if sum(c) != D or all(x == 1 for x in c): continue
        cnt = collections.Counter()
        for v, k in zip(tgt, c):
            if k: cnt[("u", v[1]) if v[0] == "u" else (v[0], v[1])] += k
        if not U.hall_ok(cnt): continue
        mono = tuple(v for v, k in zip(tgt, c) for _ in range(k))
        if law_feasible(U.S, mono): comp.append(c)
    n = len(tgt)
    A = np.array([np.array(c) - 1 for c in comp], float)
    res = linprog(np.zeros(n), A_ub=A, b_ub=-np.ones(len(comp)), bounds=[(-1000, 1000)] * n, method="highs")
    ok = res.status == 0
    names = [f"{v[0]}{v[1]}" for v in tgt]
    order = [names[i] for i in np.argsort(-res.x)] if ok else None
    print(f"{word:22s} law-feasible competitors {len(comp):5d}  LP {'FEASIBLE' if ok else 'INFEASIBLE'}  order {order} ({time.time()-t0:.0f}s)", flush=True)
