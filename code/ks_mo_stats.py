"""Reduced Y recursion in main/other form at W = max K:  M_t (main end, = B_t + 1 expected), O_t (other end).
even t: M = max((n+1) M', n+1+n O'), O = max(n+(n+1) O', n rho M');  odd t: M = max(n+(n+1) M', n rho O'), O = max((n+1) O', n+1+n M').
Start M_0 = n0+1, O_0 = n0 rho0.  Statistics: does M_t = B_t + 1 always?  O_t / M_t range; which candidate gives O_t."""
import random, sys, collections
from ks_rule import forms
random.seed(int(sys.argv[1])); C = collections.Counter(); rat = collections.defaultdict(lambda: [9, 0]); viol = 0
for _ in range(int(sys.argv[2])):
    T = random.randint(3, 10); ns = [random.randint(1, 6) if random.random() < .7 else random.randint(1, 60) for _ in range(T)]
    Wv = max(forms(ns)); rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1); L = T - 1
    B = ns[0]; M, O = ns[0] + 1, ns[0] * rho(0)
    for t in range(1, L):
        n = ns[t]; r = rho(t); B = (n + 1) * B + (2 if t % 2 else 1) * n
        if t % 2 == 0:
            Mc = [((n + 1) * M, "G"), (n + 1 + n * O, "26")]; Oc = [(n + (n + 1) * O, "H"), (n * r * M, "P1")]
        else:
            Mc = [(n + (n + 1) * M, "H"), (n * r * O, "P1")]; Oc = [((n + 1) * O, "G"), (n + 1 + n * M, "26")]
        M2, mk = max(Mc); O2, ok = max(Oc)
        if abs(M2 - (B + 1)) > 1e-9 * M2: viol += 1
        C[("M", mk)] += 1; C[("O", ok, t % 2)] += 1; M, O = M2, O2
        q = O / M; key = t % 2; rat[key][0] = min(rat[key][0], q); rat[key][1] = max(rat[key][1], q)
print("M_t != B_t + 1:", viol); print(dict(C)); print({k: (round(a, 4), round(b, 4)) for k, (a, b) in rat.items()})
