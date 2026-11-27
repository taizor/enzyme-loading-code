"""Direct check of the composition theorem on cascades too large for any expansion:
4-tier MAPK, branched 2-tier, and a branched 3-tier tree. Random states with every enzyme loading <= 1
(free >= sum of ALL its complexes); sign of (-1)^r e_r(M) evaluated at 40 digits (e_r = det(V^T M V))."""
import sys, numpy as np, mpmath as mp
from famlaws import build_ext, family_laws
from scipy.linalg import null_space
mp.mp.dps = 40
M3 = [("E1","KKK","KKKp"),("E2","KKKp","KKK"),("KKKp","KK","KKp"),("KKKp","KKp","KKpp"),("P2","KKpp","KKp"),("P2","KKp","KK"),
      ("KKpp","K","Kp"),("KKpp","Kp","Kpp"),("P3","Kpp","Kp"),("P3","Kp","K")]
dual = lambda E, P, s: [(E, s, s+"p"), (E, s+"p", s+"pp"), (P, s+"pp", s+"p"), (P, s+"p", s)]
NETS = {"4tier": M3 + dual("Kpp", "P4", "H"),
        "branch2": M3[:6] + dual("KKKp", "Q2", "LL"),
        "tree3": M3 + dual("KKKp", "Q2", "LL") + dual("LLpp", "Q3", "N") + [("Kpp", "H", "Hp"), ("P4", "Hp", "H")]}
for name, conv in NETS.items():
    crn, sp = build_ext(conv); L, _, _ = family_laws(crn); ix = {s: i for i, s in enumerate(sp)}
    n = crn.Sp; r = np.linalg.matrix_rank(crn.S); k = crn.ker.shape[1]
    V = mp.matrix(null_space(L).tolist())
    enz = sorted({E for E, _, _ in conv}); cpl = {E: [s for s in sp if s.startswith(E + ":")] for E in enz}
    rng = np.random.default_rng(1); worst = mp.inf; N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    for t in range(N):
        J = crn.ker @ (rng.normal(0, 1, k) * np.exp(rng.normal(0, 1.5, k)))
        a = np.abs(J) * (1 + np.exp(rng.normal(0, 2, crn.R)))
        f, b = (a + J) / 2, (a - J) / 2
        x = np.exp(rng.normal(0, 2, n))
        for E in enz: x[ix[E]] = sum(x[ix[c]] for c in cpl[E]) * (1 + np.exp(rng.normal(-2, 2)))
        Kt = mp.matrix((f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T).tolist())
        M = mp.matrix(crn.S.tolist()) * Kt
        for j in range(n):
            for i in range(n): M[i, j] /= x[j]
        A = V.T * M * V
        # normalise by the product of row norms (Hadamard) so the value is scale-free
        h = mp.mpf(1)
        for i in range(A.rows): h *= mp.norm(A[i, :])
        v = (-1) ** r * mp.det(A) / h
        worst = min(worst, v)
    print(f"{name}: species {n}, rank {r}, {N} loading<=1 states: min normalised (-1)^r e_r = {mp.nstr(worst, 5)}"
          f"  -> {'all stable sign' if worst > 0 else 'WRONG SIGN FOUND'}", flush=True)
