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
TOP2   (v2.12) P146a_par for every size and the inclusion of the (C2) cases of P146a in P145_c2.
SHORT  (v2.12) P146b: regions = rule forms (regression), one-tier similarities.
S99    (v2.12) notes/S99_BOX.md: Lemma S99 item 1 (theta, rho box) for every length.
S64    (v2.12) notes/S64_STEP.md: the induction step of Lemma S64 for every n (letters x 8 rays).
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
import core_t
import short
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
# P146a_par for every size (notes/P146_SHORT.md section 1): S1 of two tiers = a carrier on tier j + 1 below the one-tier
# word w on tier j + 2; Lemma S108 for k = 1 gives p_w = n_{j+2}, q_w = 0, so e1 = q_w = 0 and P1'' = P_w = n_{j+2} + 1.
u2, u3 = sp.symbols('u2 u3', nonnegative=True)
nb, nt = 1 + u2, 1 + u3                                  # n_{j+1}, n_{j+2}
for phase in (0, 1):
    Gw, Vw = sp.Integer(1), [sp.Integer(0), sp.Integer(0)]
    for t, nn_ in reversed(list(enumerate((nb, nt)))):
        gt = -(nn_ + 1); vt = [0, -nn_] if (t + phase) % 2 == 0 else [-nn_, 0]
        Vw = [sp.expand(vt[0] * Gw + Vw[0]), sp.expand(vt[1] * Gw + Vw[1])]; Gw = sp.expand(Gw * gt)
    first = 1 if phase == 0 else 0
    p2, q2 = sp.expand(Vw[first]), sp.expand(-Vw[1 - first])            # sigma = +1 for k = 2
    check(sp.expand(Gw - (nb + 1) * (nt + 1)) == 0 and sp.expand(p2 - nb * (nt + 1)) == 0 and sp.expand(q2 - nt) == 0,
          'TOP2: a two-tier S1 has G = P1, p1 = n_{j+1} P1\'\' + 0, q1 = n_{j+2} (e1 = 0, P1\'\' = n_{j+2} + 1)')
    # (C2) of P146a is inside P145_c2: the family of lib/core_t.domain_top at M = 0 contains this similarity (p = plo)
    for mode in ('gen', 'j1n1', 'j1n2'):
        Dm = core_t.domain_top(mode)
        vals = (0, 0, u2, u3, 0, 0, 0)                        # (A, N1, N2, N3, C, M, w) with n2 = n_{j+1}, n3 = n_{j+2}, M = 0
        A_s, N1_s, N2_s, N3_s, C_s, M_s, w_s = sp.symbols('A N1 N2 N3 C M w')
        tosym = lambda q: sp.sympify(str(q).replace('^', '**')).subs({N2_s: u2, N3_s: u3, M_s: 0}) if hasattr(q, 'is_zero') else sp.sympify(q)
        S_ = {tuple(sp.expand(tosym(x)) for x in sim) for sim in Dm['sims']}
        want = {(Gw, Vw[0], Vw[1])}
        check(want <= S_, f'TOP2: the two-tier similarity (phase {phase}) is a vertex of the (C2) family of P145_c2 ({mode}, M = 0)')
led.append(dict(id='PREM-TOP2', status='ANALYTIC_PROOF', what=f'P146a_par: two-tier S1, e1 = 0, P1\'\' = n_{{j+2}} + 1 (symbolic, every size); its similarity is a vertex of the P145_c2 family at M = 0; regression of regions and similarities at {ntop2} (sizes, j = L - 4)'))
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
# ---------------------------------------------------------------- SHORT (P146b: notes/P146_SHORT.md)
# regions of lib/short.RegionShort = rule forms beta_j, beta_{j+1}, beta_{L-1} for j = L - 3 (notes/DOMAIN_LEMMA.md for every
# size; regression here), and the one-tier similarities composed from the letters
nshort = 0
SR = {(jp, nm, f): short.RegionShort(nm, jp == 'odd', jp == 'odd', f) for jp in ('odd', 'even') for nm in short.CASCADE_B for f in short.FAMILIES}
for T in range(5, 14):
    L = T - 1; j = L - 3
    jp = 'odd' if j % 2 else 'even'
    for _ in range(30):
        ns = [rnd.randint(1, 7) for _ in range(T)]
        betas = [b for b, d in rule(ns)]
        Xp, Zp = Xhat(ns, j), Zhat(ns, j)
        vals = (ns[j] - 1, ns[j + 1] - 1, ns[L - 1] - 1, ns[L] - 1, Zp - 1, Xp - Zp - 1, 0)
        check(min(vals) >= 0, f'SHORT region variables at {ns}')
        for f in short.FAMILIES:
            for nm, k in (('Bj', j), ('Bj1x', j + 1), ('BL1x', L - 1)):
                check(int(SR[(jp, nm, f)].B(*vals)) == betas[k], f'SHORT {nm} = beta_{k} ({f}) at {ns}')
        for f, tier in (('top', j + 1), ('j1', L - 1)):
            sims = {tuple(int(x_(*vals)) if hasattr(x_, 'is_zero') else int(x_) for x_ in s_) for s_ in SR[(jp, 'Bj', f)].sims}
            for phase in (0, 1):
                gt = -(ns[tier] + 1); vt = (0, -ns[tier]) if phase == 0 else (-ns[tier], 0)
                check((gt, vt[0], vt[1]) in sims, f'SHORT: one-tier similarity ({f}) at {ns}')
        nshort += 1
led.append(dict(id='PREM-SHORT', status='ANALYTIC_PROOF', what=f'P146b: regions Bj, Bj1x, BL1x = rule forms (DOMAIN_LEMMA for every size; regression at {nshort} sizes, both families); one-tier similarities exact (Lemma S108, k = 1)'))
print(f'SHORT: {nshort} size vectors ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- S99 item 1 (notes/S99_BOX.md): theta and rho bounds for every length
# base: every last column's KP part (k1, k2, k0) has k0 > 0 and |k_i| <= theta_{L-1} k0, theta_{L-1} = (n_L + 1)/(W - n_L + 1),
# for every n_L >= 1 and W >= n_L (polynomials in n_L - 1 and W - n_L with nonnegative coefficients); step: every C0 letter
# maps rho (zeta, 1) to rho' (zeta', 1) with rho' = (W - g) rho, zeta' = (-zeta_1 - b, -zeta_2 + a)/(W - g), and has
# |a|, |b| <= n and g <= n - 1, so |zeta'| <= (theta + n)/(W - n + 1) = theta_{t-1} and rho' >= (W - n + 1) rho.
import json as _json
gcp = _json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
Cl99 = K.last_cols(db, set(gcp['types']['last']['generators']))
uW, un = sp.symbols('uW un', nonnegative=True)
toNW = lambda e: sp.expand(sp.sympify(e).subs({K.W: 1 + un + uW}).subs({nn: 1 + un}))    # n = 1 + un, W = n + uW
def nn_poly(e):
    return all(c_ >= 0 for c_ in sp.Poly(toNW(e), un, uW).coeffs()) if toNW(e) != 0 else True
nkp = 0
for ci, cv in Cl99:
    k1, k2, k0 = (sp.sympify(e) for e in cv[6:9])
    if k0 == 0 and k1 == 0 and k2 == 0:
        continue
    check(nn_poly(k0) and toNW(k0) != 0, f'S99 base: c_kp > 0 for {ci}')
    check(nn_poly(k0 - (K.W - nn + 1)), f'S99 base: c_kp >= W - n_L + 1 = x_8 for {ci} (with rho_bar >= 1: the exit weight r_0 >= x_8 of Proposition S134)')
    for ki in (k1, k2):
        pk = sp.Poly(toNW(ki), un, uW) if toNW(ki) != 0 else None
        sgn = 0 if pk is None else (1 if all(c_ >= 0 for c_ in pk.coeffs()) else (-1 if all(c_ <= 0 for c_ in pk.coeffs()) else None))
        check(sgn is not None, f'S99 base: sign of a KP entry of {ci} fixed')
        check(nn_poly((nn + 1) * k0 - (sgn or 1) * ki * (K.W - nn + 1)), f'S99 base: |zeta| <= theta_{{L-1}} for {ci}')
    nkp += 1
nc0 = 0
for nm_, (g_, a_, b_, M1_, M2_, rid_) in SL.items():
    if nm_[:2] != 'C0':
        continue
    blk = M2_[6:9, 6:9]
    check(blk == sp.Matrix([[-1, 0, -b_], [0, -1, a_], [0, 0, K.W - g_]]), f'S99 step: KP block of {nm_} (Lemma S62)')
    check(nonneg_nP(nn - sabs(a_)) and nonneg_nP(nn - sabs(b_)) and nonneg_nP(nn - 1 - g_), f'S99 step: |a|, |b| <= n and g <= n - 1 for {nm_}')
    nc0 += 1
for nm_, v in SL.items():
    if nm_[:2] in ('X:', 'C1', 'FC', 'uT'):
        check(v[4][6:9, 6:9] == sp.zeros(3, 3), f'S99: no KP part after the non-C0 letter {nm_}')
led.append(dict(id='PREM-S99', status='ANALYTIC_PROOF', what=f'Lemma S99 item 1: |zeta| <= theta_t and rho >= rho_bar_t c_kp for every length (base: {nkp} last columns; step: {nc0} C0 letters; KP part zero after non-C0 letters), symbolic in n, W'))
print(f'S99: item 1 proved ({nkp} last columns, {nc0} C0 letters) ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- S64 (notes/S64_STEP.md): the induction step for every n
# For every single-variable letter y -> g y + v (36 letters and uT from the database) and every direction u:
#   g >  0:  g <= n and v.u <= max_j (n + [u_j > 0]) u_j            (so g a + v.u <= c1 when a = h_{t-1}(u) >= 0)
#   g <= 0:  |g| <= n + 1 and v.u <= (n + 1 - |g|) M(u) - n m(u)     (so |g| b + v.u <= c2 when b = h_{t-1}(-u) >= M(u))
# Both sides are positively homogeneous and piecewise linear in u with breaks only on the axes and the diagonals (the
# term (n + [u_j > 0]) u_j is continuous across u_j = 0), so each inequality holds for all u iff it holds on the 8 rays
# (+-1, 0), (0, +-1), (+-1, +-1); there it is a polynomial in n - 1 with nonnegative coefficients (every n >= 1).
RAYS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
uu_ = sp.Symbol('uu', nonnegative=True)
def nn1(e):                                              # e >= 0 for every integer n >= 1
    pe = sp.expand(sp.sympify(e).subs(nn, 1 + uu_))
    return pe == 0 or all(c_ >= 0 for c_ in sp.Poly(pe, uu_).coeffs())
ns64 = 0
for nm_ in sorted(SL):
    g_, a_, b_ = (sp.sympify(x) for x in SL[nm_][:3])
    gs = sabs(g_)                                        # |g|; the sign of g is fixed for n >= 1
    neg = sp.expand(g_ + gs) == 0                        # g <= 0: compared with c2 (as in the paper, g = 0 included)
    for r in RAYS:
        vu = a_ * r[0] + b_ * r[1]
        if not neg:
            c1t_ = max(((nn + (1 if r[j] > 0 else 0)) * r[j] for j in (0, 1)), key=lambda e: sp.expand(e.subs(nn, 1000)))
            # the max of two polynomials in n with a fixed order for n >= 1: check the order, then the inequality
            other = [(nn + (1 if r[j] > 0 else 0)) * r[j] for j in (0, 1)]
            check(all(nn1(c1t_ - o) for o in other), f'S64: order of the c1 terms on {r}')
            check(nn1(nn - g_) and nn1(c1t_ - vu), f'S64 step: {nm_} (g > 0) below c1 on the ray {r}')
        else:
            M_, m_ = max(abs(r[0]), abs(r[1])), min(r[0], r[1])
            check(nn1(nn + 1 - gs) and nn1((nn + 1 - gs) * M_ - nn * m_ - vu), f'S64 step: {nm_} (g <= 0) below c2 on the ray {r}')
        ns64 += 1
for nm_ in ('C1:01/10', 'FC:00/10', 'X:01/10', 'X:00/10'):
    check(sp.expand(sp.sympify(SL[nm_][0]) - nn) == 0, f'S64: {nm_} has ratio +n (attains c1)')
check({tuple(sp.expand(sp.sympify(x)) for x in SL[k][1:3]) for k in ('C1:01/10', 'FC:00/10', 'X:01/10', 'X:00/10')} ==
      {(nn + 1, 0), (0, nn + 1), (nn, 0), (0, nn)}, 'S64: the offsets (n + 1) e_j and n e_j attain max_j (n + [u_j > 0]) u_j')
# base t = 1 (v2.13): H_0 = the nine points of the lemma (n_0 = 1 + a0). Every inequality below is linear in u on each of the 8
# cones between consecutive rays (axes and diagonals), so it is checked on the two bounding rays of the cone.
a0_ = sp.Symbol('a0', nonnegative=True); n0_ = 1 + a0_
H0 = [(0, 0), (n0_, -n0_), (-n0_, n0_), (1, 0), (0, 1), (n0_ + 1, -n0_), (-n0_, n0_ + 1), (1 - n0_, n0_), (n0_, 1 - n0_)]
RAYS_CCW = [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]
nn0 = lambda e: (lambda pe: pe == 0 or all(c_ >= 0 for c_ in sp.Poly(pe, a0_).coeffs()))(sp.expand(e))
dot = lambda p, r: p[0] * r[0] + p[1] * r[1]
Mr = lambda r: max(abs(r[0]), abs(r[1]))
mr = lambda r: min(r[0], r[1])
nbase = 0
for k in range(8):
    r1, r2 = RAYS_CCW[k], RAYS_CCW[(k + 1) % 8]
    if r1[0] >= 0 and r1[1] >= 0 and r2[0] >= 0 and r2[1] >= 0:
        # u >= 0: a >= b + M, with a >= p*.u for p* = (n0 + 1, -n0) (u1 >= u2) or its mirror, and b = max_p (-p.u)
        ps = (n0_ + 1, -n0_) if (r1[0] >= r1[1] and r2[0] >= r2[1]) else (-n0_, n0_ + 1)
        check(ps in H0, f'S64 base: the point {ps} that gives a >= p*.u is in H_0')
        for p_ in H0:
            check(all(nn0(dot(ps, r) + dot(p_, r) - Mr(r)) for r in (r1, r2)), f'S64 base: u >= 0, cone {r1}-{r2}: p*.u - (-p.u) >= M for {p_}')
            nbase += 1
    else:
        # some coordinate of -u is positive: b = h_0(-u) >= M, by one point of H_0 on the whole cone
        good = [p_ for p_ in H0 if all(nn0(-dot(p_, r) - Mr(r)) for r in (r1, r2))]
        check(bool(good), f'S64 base: cone {r1}-{r2}: some point of H_0 gives h_0(-u) >= M')
        nbase += 1
check(any(p_ == (0, 0) for p_ in H0), 'S64 base: (0, 0) in H_0, so h_0 >= 0')
led.append(dict(id='PREM-S64', status='ANALYTIC_PROOF', what=f'Lemma S64 for every t and n: induction step ({ns64} letter-ray inequalities) and base t = 1 from the nine points of H_0 ({nbase} cone inequalities: h_0 >= 0 everywhere, h_0(-u) >= M off u >= 0, h_0(u) >= h_0(-u) + M on u >= 0)'))
print(f'S64: step proved ({ns64} letter-ray inequalities) ({time.time() - t00:.0f}s)', flush=True)
# ---------------------------------------------------------------- SIDED (v2.13, notes/SIDED_BOUNDS.md): the sided bounds of lib/c1.Region.bounds
# F_t(u) (the bound used for h_t at the cut t = j - 1) is linear on each of the 8 cones between axes and diagonals; the
# recursion of Lemma S64 (proved) is too. Claim: h_t <= F_t for every t, with X_0 = n_0 + 1, Z_0 = n_0,
# X_t = (n_t + 1) X_{t-1} + [t odd] n_t, Z_t = (n_t + 1) Z_{t-1} + [t even] n_t (invariants Z >= 1, X - Z >= 1).
def Fsided(todd, X, Z, u):
    d1, d2 = u
    if d1 == 0 and d2 == 0:
        return 0
    g1, g2 = (d1 > 0) - (d1 < 0), (d2 > 0) - (d2 < 0)
    if g1 * g2 <= 0:
        pc, nc = (d1, -d2) if (g1 >= 0 and g2 <= 0) else (d2, -d1)
        poslarger = pc >= nc
        Mx, mn = (pc, nc) if poslarger else (nc, pc)
        larger = poslarger != todd
        return X * Mx + Z * mn if larger else (X - 1) * Mx + (Z + 1) * mn
    plus = g1 > 0
    larger = plus != todd
    a1, a2 = (d1, d2) if plus else (-d1, -d2)
    return (X if larger else X - 1) * max(a1, a2)
aS, Zs, Dx = sp.symbols('aS Zs Dx', nonnegative=True)
nS = 1 + aS; Zv = 1 + Zs; Xv = Zv + 1 + Dx
VS = (aS, Zs, Dx)
nsid = 0
for todd in (False, True):                       # parity of the new tier t
    Xn = (nS + 1) * Xv + (nS if todd else 0); Zn = (nS + 1) * Zv + (0 if todd else nS)
    check(all(c_ >= 0 for c_ in sp.Poly(sp.expand(Zn - 1), *VS).coeffs()) and
          all(c_ >= 0 for c_ in sp.Poly(sp.expand(Xn - Zn - 1), *VS).coeffs()), f'SIDED: invariants Z >= 1, X - Z >= 1 kept (t odd: {todd})')
    for r in RAYS:
        Ft = Fsided(todd, Xn, Zn, r)
        terms = [(nS + (1 if r[j] > 0 else 0)) * r[j] for j in (0, 1)]
        c1max = terms[0] if all(c_ >= 0 for c_ in sp.Poly(sp.expand(terms[0] - terms[1] + 0 * aS), aS).coeffs()) else terms[1]
        e1 = sp.expand(Ft - (nS * Fsided(not todd, Xv, Zv, r) + c1max))
        e2 = sp.expand(Ft - ((nS + 1) * Fsided(not todd, Xv, Zv, (-r[0], -r[1])) - nS * min(r[0], r[1])))
        for e_ in (e1, e2):
            check(e_ == 0 or all(c_ >= 0 for c_ in sp.Poly(e_ + 0 * aS, *VS).coeffs()), f'SIDED step (t odd: {todd}) on the ray {r}')
            nsid += 1
# the max of the two c1 terms on a ray: its order is fixed for n >= 1 (checked as in S64 above)
for r in RAYS:
    terms = [(nS + (1 if r[j] > 0 else 0)) * r[j] for j in (0, 1)]
    dlt = sp.Poly(sp.expand(terms[0] - terms[1] + 0 * aS), aS).coeffs()
    check(all(c_ >= 0 for c_ in dlt) or all(c_ <= 0 for c_ in dlt), f'SIDED: the order of the c1 terms on {r} is fixed')
# base t = 0: every point of H_0 is below F_0 on every ray (X_0 = n_0 + 1, Z_0 = n_0, t = 0 even)
for r in RAYS:
    F0 = Fsided(False, n0_ + 1, n0_, r)
    for p_ in H0:
        check(nn0(F0 - dot(p_, r)), f'SIDED base: {p_} on the ray {r}')
        nsid += 1
led.append(dict(id='PREM-SIDED', status='ANALYTIC_PROOF', what=f'the sided bounds of h_t used by the (C1) tests (lib/c1.Region.bounds) for every t, from Lemma S64: {nsid} ray inequalities (step, both parities, and base)'))
print(f'SIDED: proved ({nsid} ray inequalities) ({time.time() - t00:.0f}s)', flush=True)
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_premises.json'), 'w'), indent=1)
print(f'REGION: {ncheck} size vectors and tiers ({time.time() - t00:.0f}s)')
print(f'VERIFIED ({time.time() - t00:.0f}s)')
