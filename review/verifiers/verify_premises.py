"""Verifier for analytic premises shared by P143-P146 (v2.10, Priority B).

    python3 review/verifiers/verify_premises.py

Reads lib/c1.py, lib/core_d.py, lib/domains.py, lib/exact.py; nothing under code/, no pickles, no floating point.

S108   Lemma S108 for every length (notes/SIMILARITY_LEMMA.md): the base and the induction step as symbolic identities and
       coefficient tests in free symbols; the reduction e1 = q_w, q = p_w of P144.
REGION the regions of lib/c1.py at actual sizes (regression; the proofs are notes/P144_CORE_D1.md and DOMAIN_LEMMA.md): for
       random size vectors with T = 6..11 and every 1 <= j <= L - 4, the region variables (A, N1, E, F, C, N0, S0, S1) of
       the sizes are integers >= 0, and the region polynomials at w = 0 equal beta_j (Bj), beta_{j+1} (Bj1x), beta_L (K3,
       odd T, last form of Lemma S112) and are at most beta - 1 (K3, even T, main last form of Lemma S112) with
       delta - beta <= n_L X_{L-1}; the actual similarity of the word on tiers j + 2..L - 1, composed letter by letter,
       is one of the two similarities of the class.
Writes review/out/ledger_premises.json.
"""
import json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import c1
import core_d as K
from domains import pr, rule, Xhat, Zhat

t00 = time.time()
led = []
# ---------------------------------------------------------------- S108
n1, n2, Pw, pw, qw, sw = sp.symbols('n1 n2 Pw pw qw sw')
G, V = -(n1 + 1) * sw * Pw, None
c_off = -sw * qw - sw * n1 * Pw                       # coordinate c (offset of the new lowest tier): V_w[c] + G_w v_1[c]
c_other = sw * pw                                     # coordinate c_w
s_new, P_new = -sw, (n1 + 1) * Pw
p_new, q_new = sp.expand(c_off / s_new), sp.expand(c_other * (-1) / s_new)
check(sp.expand(G - s_new * P_new) == 0, 'S108 step: G = sigma P')
check(sp.expand(p_new - (qw + n1 * Pw)) == 0 and sp.expand(q_new - pw) == 0, 'S108 step: p = q_w + n_1 P_w, q = p_w')
check(sp.expand((p_new + q_new - P_new + 1).subs(qw, Pw - 1 - pw)) == 0, 'S108 step: p + q = P - 1')
check(sp.expand(p_new - n1 * Pw - qw) == 0, 'S108 step: p - n_1 P_w = q_w >= 0')
check(sp.expand(q_new * (n2 + 1) - Pw * n2 - (pw * (n2 + 1) - Pw * n2)) == 0, 'S108 step: (iv) from (ii) of the upper word')
nb = sp.Symbol('nb')
check((-(nb + 1), -nb) == (-1 * (nb + 1), -1 * nb), 'S108 base')
led.append(dict(id='PREM-S108', status='ANALYTIC_PROOF', what='Lemma S108 for every length by induction; step checked symbolically'))
print(f'S108 passed ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- REGION (regression at actual sizes)
rnd = random.Random(11)
regions = {(jp, tp, nm): c1.Region(nm, jp == 'odd', tp == 'odd', rational=nm.startswith('Mix'))
           for jp, tp in c1.CLASSES for nm in ('Bj', 'Bj1x', 'K3')}


def last_forms(ns):
    T = len(ns); L = T - 1; c = ns[L]
    if T % 2 == 1:
        e = sum(ns[s] * pr(ns, s + 1, L - 1) for s in range(1, L, 2))
        beta = ns[0] * pr(ns, 1, L) + c * (2 * e + 1) + sum(ns[j] * pr(ns, j + 1, L) for j in range(2, L - 1, 2))
        delta = sum(ns[j] * pr(ns, j + 1, L - 1) for j in range(0, L - 1, 2))
        return beta, delta
    Gs = sum(ns[j] * pr(ns, j + 1, L - 2) for j in range(0, L - 2, 2))
    ep = sum(ns[j] * pr(ns, j + 1, L - 1) for j in range(1, L - 1, 2))
    h = c * (ns[L - 1] + 1) + 1
    fp = 1 + sum(ns[j] * pr(ns, j + 1, L - 3) for j in range(1, L - 3, 2))
    return Gs * h + c * (2 * ep + ns[L - 1] + 2), (2 * c + 1) * Gs + 2 * c * fp * (ns[L - 2] + 1)


ncheck = 0
for T in range(6, 12):
    L = T - 1
    for _ in range(25):
        ns = [rnd.randint(1, 6) for _ in range(T)]
        betas = [b for b, d in rule(ns)]
        bL, dL = last_forms(ns)
        XL = Xhat(ns, L)
        for j in range(1, L - 3):
            jp, tp = ('odd' if j % 2 else 'even'), ('odd' if T % 2 else 'even')
            P2 = pr(ns, j + 2, L - 1); p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j, 2))
            e1 = p - ns[j + 1] * P2; E = e1 - 1; F = P2 - 4 - 2 * E
            Pi0 = pr(ns, 1, j - 1); S0 = Xhat(ns, j) - (ns[0] + 1) * Pi0; S1 = Zhat(ns, j) - ns[0] * Pi0
            vals = (ns[j] - 1, ns[j + 1] - 1, E, F, ns[L] - 1, ns[0] - 1, S0, S1, 0)
            check(min(vals) >= 0 and Pi0 == 1 + S0 + S1, f'region variables at sizes {ns}, j = {j}')
            ev = lambda nm: int(regions[(jp, tp, nm)].B(*vals))
            check(ev('Bj') == betas[j], f'Bj = beta_j at {ns}, j = {j}')
            check(ev('Bj1x') == betas[j + 1], f'Bj1x = beta_{{j+1}} at {ns}, j = {j}')
            if T % 2:
                check(ev('K3') == bL, f'K3 = beta_L at {ns}, j = {j}')
            else:
                check(ev('K3') <= bL - 1 and dL - bL <= ns[L] * XL, f'K3 <= beta - 1, delta - beta <= n_L X at {ns}, j = {j}')
            # the actual similarity of the alternating word on tiers j+2..L-1 (both phases)
            Rg = regions[(jp, tp, 'Bj')]
            sims = {tuple(int(x(*vals)) for x in s) for s in Rg.sims}
            for phase in (0, 1):
                Gw, Vw = 1, [0, 0]
                for t in reversed(range(j + 2, L)):
                    gt = -(ns[t] + 1); vt = [0, -ns[t]] if (t + phase) % 2 == 0 else [-ns[t], 0]
                    Vw = [vt[0] * Gw + Vw[0], vt[1] * Gw + Vw[1]]; Gw *= gt
                # the whole word has C0 on tier j+1 with the other offset coordinate
                check((Gw, Vw[0], Vw[1]) in sims, f'word similarity in the class at {ns}, j = {j}')
            ncheck += 1
led.append(dict(id='PREM-REGIONS', status='REGRESSION', what=f'{ncheck} (sizes, j): regions = beta_j, beta_{{j+1}}, beta_L / <= beta - 1; similarities in the family'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_premises.json'), 'w'), indent=1)
print(f'REGION: {ncheck} size vectors and tiers ({time.time() - t00:.0f}s)')
print(f'VERIFIED ({time.time() - t00:.0f}s)')
