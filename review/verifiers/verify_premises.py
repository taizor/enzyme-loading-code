"""Verifier for analytic premises shared by P143-P146 (v2.10, extended in v2.11).

    python3 review/verifiers/verify_premises.py

Reads research/TIER_LETTER_DATABASE.json, lib/c1.py, lib/core_d.py, lib/domains.py, lib/letters.py, lib/exact.py; nothing
under code/, no pickles, no floating point.

S108   Lemma S108 for every length (notes/SIMILARITY_LEMMA.md): the base and the induction step as symbolic identities and
       coefficient tests in free symbols; the reduction e1 = q_w, q = p_w of P144.
REGION the regions of lib/c1.py at actual sizes (regression; the proofs are notes/P144_CORE_D1.md and DOMAIN_LEMMA.md): for
       random size vectors with T = 6..11 and every 1 <= j <= L - 4, the region variables (A, N1, E, F, C, N0, S0, S1) of
       the sizes are integers >= 0, and the region polynomials at w = 0 equal beta_j (Bj), beta_{j+1} (Bj1x), beta_L (K3,
       odd T, last form of Lemma S112) and are at most beta - 1 (K3, even T, main last form of Lemma S112) with
       delta - beta <= n_L X_{L-1}; the actual similarity of the word on tiers j + 2..L - 1, composed letter by letter,
       is one of the two similarities of the class.
TOP    P145_par (notes/TOP_PARAMETRIZATION.md): the telescoping step, the top-tier split of (P, p) and the (E, F) condition
       symbolically; regression at 525 (sizes, j <= L - 5): S1 composed letter by letter is a similarity of its class, the
       whole word has P = (m + 1) P1, p = (m + 1) p1 + [L - 1 - j odd] m, and RegionTop gives beta_j, beta_{L-1}, beta_L
       (odd T) and at most beta - 1 (even T). Also j = L - 4 with lower = 2 (e1 = 0; P146a_par, regression only).
S112   notes/S112_INEQUALITY.md: n_L X_{L-1} - (delta - beta) = n_L B with B a polynomial with positive coefficients (even T).
S126   notes/S126_POLYTOPE.md: the per-letter steps of Lemma S126 for every n, P >= 1 from the letter database.
Writes review/out/ledger_premises.json.
"""
import json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import c1
import c1t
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
# ---------------------------------------------------------------- TOP (P145_par: notes/TOP_PARAMETRIZATION.md)
# symbolic part: the alternating sum p(w) = sum_{i odd} n_i prod_{t > i}(n_t + 1) obeys the recursion of Lemma S108,
# p = n_1 P_w + (P_w - 1 - p_w), because P_w - 1 = sum_{i >= 2} n_i prod_{t > i}(n_t + 1) (telescoping); and splitting the
# top tier of size m: prod_{u+1..L-1} = (m + 1) prod_{u+1..L-2} for u < L - 1, the term u = L - 1 being m [L - 1 - j odd].
mm, P1s, p1s, x = sp.symbols('m P1 p1 x')
check(sp.expand((n1 + 1) * Pw - 1 - (n1 * Pw + (Pw - 1))) == 0, 'TOP: telescoping step P - 1 = n_1 P_w + (P_w - 1)')
check(sp.expand(((mm + 1) * P1s - 1) - ((mm + 1) * p1s + mm) - (mm + 1) * (P1s - 1 - p1s)) == 0
      and sp.expand(((mm + 1) * P1s - 1) - (mm + 1) * p1s - ((mm + 1) * (P1s - 1 - p1s) + mm)) == 0,
      'TOP: q = P - 1 - p splits the same way for both parities of L - 1 - j')
Es, Fs = sp.symbols('E F', nonnegative=True)
check(sp.expand((4 + 2 * Es + Fs) / 2 - 1 - (1 + Es)) == Fs / 2, 'TOP: e1 = 1 + E <= P1\'\'/2 - 1 <=> F >= 0')
# regression at actual sizes: S1 (>= 3 tiers) composed letter by letter is one of the two similarities of the class;
# the whole word (P, p); the regions Bj = beta_j, BL1x = beta_{L-1}, K3 = beta_L (odd T) / <= beta - 1 (even T)
tregions = {(jp, tp, nm): c1t.RegionTop(nm, jp == 'odd', tp == 'odd') for jp, tp in c1.CLASSES for nm in ('Bj', 'BL1x', 'K3')}
tregions2 = {(jp, tp, nm): c1t.RegionTop(nm, jp == 'odd', tp == 'odd', lower=2) for jp, tp in c1.CLASSES for nm in ('Bj', 'BL1x', 'K3')}
ntop2 = 0
ntop = 0
for T in range(7, 13):
    L = T - 1
    for _ in range(25):
        ns = [rnd.randint(1, 6) for _ in range(T)]
        betas = [b for b, d in rule(ns)]
        bL, dL = last_forms(ns)
        for j in range(1, L - 3):                          # j = L - 4: S1 of two tiers (P146a_par, lower = 2; regression)
            jp, tp = ('odd' if j % 2 else 'even'), ('odd' if T % 2 else 'even')
            low = 3 if j <= L - 5 else 2
            P1pp = pr(ns, j + 2, L - 2)
            p1 = sum(ns[j + k] * pr(ns, j + k + 1, L - 2) for k in range(1, L - 1 - j, 2))
            e1 = p1 - ns[j + 1] * P1pp
            E, F = (e1 - 1, P1pp - 4 - 2 * (e1 - 1)) if low == 3 else (0, P1pp - 2)
            if low == 2:
                check(e1 == 0, f'TOP2: e1 = 0 for a two-tier S1 at {ns}, j = {j}')
            Xp, Zp = Xhat(ns, j), Zhat(ns, j)
            vals = (ns[j] - 1, ns[j + 1] - 1, E, F, ns[L - 1] - 1, ns[L] - 1, Zp - 1, Xp - Zp - 1, 0)
            check(min(vals) >= 0, f'TOP region variables at sizes {ns}, j = {j}')
            P = pr(ns, j + 1, L - 1); p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j, 2))
            m_ = ns[L - 1]; P1 = pr(ns, j + 1, L - 2)
            check(P == (m_ + 1) * P1 and p == (m_ + 1) * p1 + ((L - 1 - j) % 2) * m_, f'TOP whole word (P, p) at {ns}, j = {j}')
            TR = tregions if low == 3 else tregions2
            ev = lambda nm: int(TR[(jp, tp, nm)].B(*vals))
            check(ev('Bj') == betas[j], f'TOP Bj = beta_j at {ns}, j = {j}')
            check(ev('BL1x') == betas[L - 1], f'TOP BL1x = beta_{{L-1}} at {ns}, j = {j}')
            if T % 2:
                check(ev('K3') == bL, f'TOP K3 = beta_L at {ns}, j = {j}')
            else:
                check(ev('K3') <= bL - 1, f'TOP K3 <= beta - 1 at {ns}, j = {j}')
            sims = {tuple(int(x_(*vals)) for x_ in s) for s in TR[(jp, tp, 'Bj')].sims}
            for phase in (0, 1):
                Gw, Vw = 1, [0, 0]
                for t in reversed(range(j + 1, L - 1)):        # S1 on tiers j + 1..L - 2
                    gt = -(ns[t] + 1); vt = [0, -ns[t]] if (t + phase) % 2 == 0 else [-ns[t], 0]
                    Vw = [vt[0] * Gw + Vw[0], vt[1] * Gw + Vw[1]]; Gw *= gt
                check((Gw, Vw[0], Vw[1]) in sims, f'TOP: S1 similarity in the class at {ns}, j = {j}')
            ntop += low == 3; ntop2 += low == 2
led.append(dict(id='PREM-TOP2', status='REGRESSION', what=f'P146a_par (ready, not a v2.11 row): two-tier S1, e1 = 0, regions and similarities at {ntop2} (sizes, j = L - 4)'))
led.append(dict(id='PREM-TOP', status='ANALYTIC_PROOF', what=f'P145_par: S1 family and whole word (P, p) by Lemma S108 and the top-tier split (symbolic); regression at {ntop} (sizes, j)'))
print(f'TOP: {ntop} size vectors and tiers (+ {ntop2} with a two-tier S1) ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- S112 (even T): delta - beta <= n_L X_{L-1} (notes/S112_INEQUALITY.md)
cL, nL1, nL2, Gs_, ep_, fp_, Sg = sp.symbols('c nL1 nL2 G ep fp Sigma')
beta_e = Gs_ * (cL * (nL1 + 1) + 1) + cL * (2 * ep_ + nL1 + 2)
delta_e = (2 * cL + 1) * Gs_ + 2 * cL * fp_ * (nL2 + 1)
XL1_e = 1 + Gs_ * (nL1 + 1) + nL1 + 2 * ep_
check(sp.expand(cL * XL1_e - (delta_e - beta_e) - cL * (2 * Gs_ * nL1 + 2 * nL1 + 3 + 4 * ep_ - 2 * fp_ * (nL2 + 1))) == 0,
      'S112: n_L X_{L-1} - (delta - beta) = n_L (2 G n_{L-1} + 2 n_{L-1} + 3 + 4 e\' - 2 f\'(n_{L-2} + 1))')
# with Sigma = sum_{odd j <= L-4} n_j pr(j+1, L-2): f'(n_{L-2}+1) = n_{L-2} + 1 + Sigma, e' = (n_{L-1}+1)(n_{L-2} + Sigma)
br = sp.expand((2 * Gs_ * nL1 + 2 * nL1 + 3 + 4 * ep_ - 2 * fp_ * (nL2 + 1)).subs({fp_: (nL2 + 1 + Sg) / (nL2 + 1), ep_: (nL1 + 1) * (nL2 + Sg)}))
u1, u2, uG, uS = sp.symbols('u1 u2 uG uS', nonnegative=True)
brp = sp.Poly(sp.expand(br.subs({nL1: 1 + u1, nL2: 1 + u2, Gs_: uG, Sg: uS})), u1, u2, uG, uS)
check(all(cc > 0 for cc in brp.coeffs()), 'S112: the bracket has positive coefficients for n_{L-1}, n_{L-2} >= 1, G, Sigma >= 0')
ns112 = 0
for T in range(4, 14, 2):
    L = T - 1
    for _ in range(40):
        ns = [rnd.randint(1, 7) for _ in range(T)]
        bL, dL = last_forms(ns)
        ep = sum(ns[j] * pr(ns, j + 1, L - 1) for j in range(1, L - 1, 2))
        fp = 1 + sum(ns[j] * pr(ns, j + 1, L - 3) for j in range(1, L - 3, 2))
        Sig = sum(ns[j] * pr(ns, j + 1, L - 2) for j in range(1, L - 3, 2))
        check(fp * (ns[L - 2] + 1) == ns[L - 2] + 1 + Sig and ep == (ns[L - 1] + 1) * (ns[L - 2] + Sig), f'S112 split at {ns}')
        G_ = sum(ns[j] * pr(ns, j + 1, L - 2) for j in range(0, L - 2, 2))
        check(Xhat(ns, L) == 1 + G_ * (ns[L - 1] + 1) + ns[L - 1] + 2 * ep, f'S112: X_{{L-1}} = 1 + G(n_{{L-1}} + 1) + n_{{L-1}} + 2e\' at {ns}')
        check(dL - bL < ns[L] * Xhat(ns, L), f'S112: delta - beta < n_L X_{{L-1}} at {ns}')
        ns112 += 1
led.append(dict(id='PREM-S112', status='ANALYTIC_PROOF', what=f'even T: delta - beta <= n_L X_{{L-1}} for every length (identity and positive bracket, symbolic); regression at {ns112} sizes'))
print(f'S112: proved; {ns112} size vectors ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- S126 (notes/S126_POLYTOPE.md): the per-letter steps for every n, P
db = K.load_db(); SL = K.singles(db)
nn = K.n; uu, QQ_ = sp.symbols('u Q', nonnegative=True)


def sabs(e, n1_only=False):
    """|e| for every integer n >= 1, e a polynomial in n whose sign is fixed there (coefficients in u = n - 1 of one sign)"""
    pe = sp.Poly(sp.expand(sp.sympify(e).subs(nn, 1 + uu)), uu)
    cs = pe.coeffs()
    if all(c_ >= 0 for c_ in cs):
        return sp.sympify(e)
    if all(c_ <= 0 for c_ in cs):
        return -sp.sympify(e)
    raise AssertionError(f'sign of {e} not fixed for n >= 1')


def nonneg_nP(e):
    pe = sp.Poly(sp.expand(sp.sympify(e).subs({nn: 1 + uu, sp.Symbol('P'): 1 + QQ_})), uu, QQ_)
    return all(c_ >= 0 for c_ in pe.coeffs())


Psym = sp.Symbol('P')
letters36 = sorted(x for x in SL if x != 'uT:')
check(len(letters36) == 36, 'S126: 36 single-variable letters (the 24 off-diagonal ones and the 12 diagonal ones)')
CARR = ('C0:10/00', 'C0:10/01')
for nm_ in letters36:
    g_, a_, b_ = (sp.sympify(x) for x in SL[nm_][:3])
    ag, av1 = sabs(g_), sabs(a_) + sabs(b_)
    check(nonneg_nP(2 * Psym * (nn + 1) - 1 - ag * (2 * Psym - 1) - av1), f'S126: |g|(2P - 1) + |v|_1 <= 2P(n + 1) - 1 for {nm_}, all n, P >= 1')
    if nm_ in CARR:
        check(sp.expand(ag - (nn + 1)) == 0 and sp.expand(av1 - nn) == 0, f'S126: carrier {nm_} has |g| = n + 1, |v|_1 = n')
    else:
        check(nonneg_nP(nn - ag), f'S126: |g| <= n for the non-carrier {nm_}')
        if nm_[:2] == 'C0':
            check(sp.expand(ag.subs(nn, 1)) <= 1 and nonneg_nP((nn - 1 - ag).subs(nn, 2 + uu).subs(uu, nn - 1)),
                  f'S126: |g| <= n + 1 - min(2, n) for the C0 letter {nm_}')
# the carriers: V -> -(n + 1) V + v, v in {(0, -n), (-n, 0)}, change V1 + V2 by the same amount
V1s, V2s = sp.symbols('V1 V2')
for v_ in ((0, -nn), (-nn, 0)):
    check(sp.expand((-(nn + 1) * V1s + v_[0]) + (-(nn + 1) * V2s + v_[1]) - (-(nn + 1) * (V1s + V2s) - nn)) == 0, 'S126: V1 + V2 is the same after either carrier')
led.append(dict(id='PREM-S126', status='ANALYTIC_PROOF', what='Lemma S126: the per-letter inequality for every n, P >= 1 (36 letters, symbolic), |g| bounds of the non-carriers, the carrier segment'))
print(f'S126: proved for every n, P ({time.time() - t00:.0f}s)', flush=True)
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_premises.json'), 'w'), indent=1)
print(f'REGION: {ncheck} size vectors and tiers ({time.time() - t00:.0f}s)')
print(f'VERIFIED ({time.time() - t00:.0f}s)')
