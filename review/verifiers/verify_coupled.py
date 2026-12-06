"""v2.22: the 48 coupled tails of the class rising at L - 2 (P113_bad, Proposition S92: P114_sym, P114_cone), independently
of code/ (notes/COUPLED.md).

    python3 review/verifiers/verify_coupled.py

CLASS     every single-variable prefix on tiers 0..T is classified by its top non-carrier letter (database): C0 letters are
          the carriers; C1 (or a first letter with K part (1, (W, 0) + y)) makes it K-alive, FC (or a first letter with P part)
          P-alive, X and uT (or a first letter with f = 1 and no K, P part) dead; u_K, u_P (f = 0) give the value Lambda k_1,
          Lambda q_2. No other letter exists.
KTERM     K-alive words: value >= s_f - h_T(-s_U) + E_K - |s_c| when k_1 >= 0 and E_K = k_1 (W - m - 1) - |k_2| (m + 1) >= 0,
          m = 2 Pi' - 2 (UBOUND). The carriers act on the tail K row by (s_c, s_K) -> (-s_c - v.s_K, (W - g) s_K) (C0 block of the
          database), g <= n - 1, |v_i| <= n, so |s_c| grows by at most Lambda (k_1 + |k_2|) sum n_j/(W - n_j + 1) <= Lambda
          (k_1 + |k_2|) when W >= 2 Pi' - 3 (checked on the region). P rows: the mirror (p, q_2, q_1).
DEAD      lemma DEAD-BELLMAN: for w = (u_1, u_2) >= 0, M = max, m = min, the support function G_t of the U ratios of the dead
          words satisfies G_t(-w) <= max over tau <= t of C_tau, C_tau = Lambda_tau S_tau + E_same M - E_other m (chain from the
          stop tier tau with the carrier of ratio -(n + 1), alternating, + M on tier t), S_0 = n_0 (M - m) (first letters),
          S_tau = n_tau max(h_{tau-1}(w) + M, h_{tau-1}(-w) - m) (the seven X letters); the other carriers are dominated (ratio
          n - 1 by the stop since dead words are words; ratio -1 since G >= 0 and G_{t-1}(-w) >= M for t >= 2; at t = 1 by
          the stop). Every step is checked symbolically on the letter tables of the database; the bound is not claimed optimal.
          Cross-check against the exact recursion over all letters on explicit paths (not counted as proof).
REGION    the forms in the tau variables (lib/deadparts.py): the cut forms are those of lib/uparts.py (identical
          polynomials), S0, S1 and Pi_{1..T} from the tau variables, beta_tau and delta_tau from the rule; cross-checked on
          explicit paths against lib/domains.rule (all tau).
ALIVE     certificates (certificates/coupled_cert.json.gz) for the 48 tails, K and P rows, both parities, 8 pieces of h_T.
DEADCERT  certificates of s_f - C_tau >= 0 for the 48 U parts: tau = 0 (region of lib/uparts) and tau >= 1 (tau variables,
          parities of T and tau, both stop branches, both orders of u_1, u_2), with the constraints of Theorem 25 including
          Q_tau and z >= beta_tau.
COVERAGE  (last; enumerates the 85,440 products) the tails with a coupled U part (the 'open' parts of u_parts_cert.json.gz)
          are exactly the 48 tails of the certificate file, each with its generation path(s) (no path lost), mirror closed,
          K and P rows both nonzero.
Writes review/out/ledger_coupled.json.
"""
import gzip, json, math, os, random, sys, time
from fractions import Fraction as Fr
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import core_d as K
import domains
import uparts as U
import deadparts as D

t00 = time.time()
led = []
n, W = K.n, K.W
a, b, c = U.a, U.b, U.c
db = K.load_db()
SL = K.singles(db)
CERTF = os.path.join(R_, 'certificates', 'coupled_cert.json.gz')
cert = json.load(gzip.open(CERTF, 'rt'))
uN = sp.Symbol('uN', nonnegative=True)          # n = 1 + uN


def nn(e, vars_):
    e = sp.expand(e)
    return e == 0 or all(x >= 0 for x in sp.Poly(e, *vars_).coeffs())


# ---------------------------------------------------------------- CLASS
kinds = {}
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    kinds.setdefault(nm[:2], []).append((sp.expand(g), sp.expand(a_), sp.expand(b_)))
check(set(kinds) == {'C0', 'C1', 'FC', 'X:', 'uT'}, 'CLASS: middle letter kinds C0, C1, FC, X, uT')
first = {'K': 0, 'P': 0, 'dead': 0, 'uK': 0, 'uP': 0}
H0 = []
HD0 = []
for r in db['types']['first']:
    E = K.s53(r)
    v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if all(x == 0 for x in v):
        continue
    f, y1, y2, c_, d1, d2, p_, q1, q2 = v
    Kz, Pz = (c_, d1, d2) == (0, 0, 0), (p_, q1, q2) == (0, 0, 0)
    if f == 1:
        H0.append((y1, y2))
    if f == 1 and Kz and Pz:
        first['dead'] += 1
        HD0.append((y1, y2))
    elif f == 1 and not Kz and Pz and (c_, sp.expand(d1 - W - y1), sp.expand(d2 - y2)) == (1, 0, 0):
        first['K'] += 1
    elif f == 1 and Kz and not Pz and (p_, sp.expand(q1 - y1), sp.expand(q2 - W - y2)) == (1, 0, 0):
        first['P'] += 1
    elif f == 0 and (c_, d1, d2) == (0, 1, 0) and Pz:
        first['uK'] += 1
    elif f == 0 and Kz and (p_, q1, q2) == (0, 0, 1):
        first['uP'] += 1
    else:
        check(False, f'CLASS: first letter {r["id"]} unclassified')
check(first == {'K': 3, 'P': 3, 'dead': 3, 'uK': 1, 'uP': 1} and len(H0) == 9, f'CLASS: first letters {first}')
check(sorted(HD0, key=str) == sorted([(0, 0), (n, -n), (-n, n)], key=str), 'CLASS: dead first letters (0, 0), (n, -n), (-n, n)')
Xl = sorted(set(kinds['X:']) | set(kinds['uT']), key=str)
Cl0 = sorted(set(kinds['C0']), key=str)
check(len(Xl) == 7 and len(Cl0) == 7, 'CLASS: seven X letters (uT = X:00/00 on level 1) and seven carriers')
led.append(dict(id='CPL-CLASS', status='ANALYTIC_PROOF', what='prefixes classified by the top non-carrier letter: K-alive, P-alive, dead, '
                'u_K/u_P (f = 0); no other first or middle letter (database)'))
print(f'CLASS ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- KTERM
sg, sk1, sk2, sc_ = sp.symbols('sg sk1 sk2 sc_')
for nm, (g, a_, b_, M1, M2, rid) in SL.items():
    if nm[:2] != 'C0':
        continue
    KK = M1[3:6, 3:6]
    check(KK == M1[6:9, 6:9], f'KTERM: P block = K block for {nm}')
    img = (KK * sp.Matrix([sc_, sk1, sk2])).applyfunc(sp.expand)
    check(sp.expand(img[0] + sc_ + a_ * sk1 + b_ * sk2) == 0 and sp.expand(img[1] - (W - g) * sk1) == 0 and sp.expand(img[2] - (W - g) * sk2) == 0,
          f'KTERM: tail action (s_c, s_K) -> (-s_c - v.s_K, (W - g) s_K) for {nm}')
    gg, aa, bb = (sp.expand(x.subs(n, 1 + uN)) for x in (g, a_, b_))
    check(nn(uN - gg, (uN,)) and nn(1 + uN - aa, (uN,)) and nn(1 + uN + aa, (uN,)) and nn(1 + uN - bb, (uN,)) and nn(1 + uN + bb, (uN,)),
          f'KTERM: g <= n - 1, |a|, |b| <= n for {nm}')
for todd in (0, 1):
    f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    check(U.nonneg(f['fW'] - 2 * f['Pp'] + 3), f'KTERM: W >= 2 Pi\' - 3 on the region (parity {todd})')
for todd in (0, 1):                     # E of lib/deadparts = the statement (placeholders k_1 = A, |k_2| = B)
    f = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    check(D.alive_E(U.A, U.B, f['fW'], f['Pp']) == U.A * (f['fW'] - (2 * f['Pp'] - 2) - 1) - U.B * ((2 * f['Pp'] - 2) + 1), 'KTERM: E statement')
led.append(dict(id='CPL-KTERM', status='ANALYTIC_PROOF', what='alive words: value >= s_f - h_T(-s_U) + E - |s_c| for k_1 >= 0, E >= 0 '
                '(carrier action on the tail from the database, g <= n - 1, |v| <= n, W >= 2 Pi\' - 3, BOX-UBOUND); P rows mirrored'))
print(f'KTERM ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- DEAD (lemma DEAD-BELLMAN)
Mm, mm, hw, hmw, Gw, Gmw, Dl = sp.symbols('Mm mm hw hmw Gw Gmw Dl', nonnegative=True)   # M = m + Dl
Mv = mm + Dl
NV = (uN, mm, Dl, hw, hmw, Gw, Gmw)
for w_ in ((Mv, mm), (mm, Mv)):
    # first letters: G_0(+-w) = n_0 (M - m)
    for s in (1, -1):
        vals = [sp.expand(s * (y1 * w_[0] + y2 * w_[1])).subs(n, 1 + uN) for y1, y2 in HD0]
        check(any(sp.expand(v_ - (1 + uN) * Dl) == 0 for v_ in vals) and all(nn((1 + uN) * Dl - v_, NV) for v_ in vals),
              'DEAD: G_0(+-w) = n_0 (M - m)')
    for s, hs, hms in ((-1, hmw, hw), (1, hw, hmw)):       # direction s w: h_{t-1}(s w) = hs, h_{t-1}(-s w) = hms
        stop = [(1 + uN) * (hw + Mv), (1 + uN) * (hmw - mm)]
        for g, a_, b_ in Xl:                                  # X letter: s w.(a, b) + h_{t-1}(g s w)
            gg = sp.expand(g.subs(n, 1 + uN))
            term = sp.expand(s * (a_ * w_[0] + b_ * w_[1])).subs(n, 1 + uN) + (gg * hs if nn(gg, (uN,)) else -gg * hms)
            check(any(nn(st - term, NV) for st in stop), f'DEAD: X letter ({g}, {a_}, {b_}) below the stop, direction {s}')
        for g, a_, b_ in Cl0:                                 # carrier: s w.(a, b) + G_{t-1}(g s w)
            gg = sp.expand(g.subs(n, 1 + uN))
            Gs, Gms = (Gmw, Gw) if s == -1 else (Gw, Gmw)
            term = sp.expand(s * (a_ * w_[0] + b_ * w_[1])).subs(n, 1 + uN) + (gg * Gs if nn(gg, (uN,)) else -gg * Gms)
            chain = (2 + uN) * Gms + ((1 + uN) * Mv if s == -1 else -(1 + uN) * mm)
            if nn(gg, (uN,)):                                 # ratio n - 1 >= 0: G_{t-1}(s w) <= h_{t-1}(s w) (dead words are words)
                check(any(nn(st - term.subs(Gs, hs), NV) for st in stop), f'DEAD: carrier ratio {g} below the stop')
            elif sp.expand(gg + 2 + uN) == 0:                 # ratio -(n + 1): the chain
                check(nn(chain - term, NV), f'DEAD: carrier ratio {g} is the chain')
            else:                                             # ratio -1: below the chain when G_{t-1}(-s w) >= (M if s = 1) and >= 0
                check(sp.expand(gg + 1) == 0, 'DEAD: ratios n - 1, -(n + 1), -1 only')
                diff = sp.expand(chain - term)
                if s == -1:
                    check(nn(diff, NV), 'DEAD: ratio -1 below the chain (G >= 0)')
                else:
                    check(nn(diff.subs(Gms, Gms + Mv), NV), 'DEAD: ratio -1 below the chain when G_{t-1}(-w) >= M')
                    # t = 1: G_0(-w) = n_0 (M - m) and h_0(w) >= (n_0 + 1) M - n_0 m: the term is below the stop
                    n0s = sp.Symbol('n0s', nonnegative=True)
                    t1 = term.subs(Gms, (1 + n0s) * Dl)
                    check(nn(sp.expand(stop[0].subs(hw, (2 + n0s) * Mv - (1 + n0s) * mm) - t1), NV + (n0s,)), 'DEAD: t = 1 below the stop')
# h_0(w) >= (n_0 + 1) M - n_0 m from the first letters (n + 1, -n), (-n, n + 1)
check((n + 1, -n) in H0 and (-n, n + 1) in H0, 'DEAD: first letters (n + 1, -n) and (-n, n + 1)')
# G_{t-1}(-w) >= M for t - 1 >= 1: G >= S >= n (h(w) + M), h >= 0 ((0, 0) is a first letter ratio and X:00/00 maps to 0)
check((0, 0) in H0 and (0, 0, 0) in Xl, 'DEAD: 0 in H_t and in the dead ratios')
# chain closed form: C = Lambda S + E_same M - E_other m is the alternating chain (induction step, both parities of the new tier)
Lm, Es, Eo, nt, Sx = sp.symbols('Lm Es Eo nt Sx')
for same in (True, False):     # E_s, E_o: the sums over the segment tiers of the parity of T and of the other parity
    prev = Lm * Sx + Es * Mm - Eo * mm
    new = (nt + 1) * prev + nt * (Mm if same else -mm)
    Es2, Eo2 = ((nt + 1) * Es + nt, (nt + 1) * Eo) if same else ((nt + 1) * Es, (nt + 1) * Eo + nt)
    check(sp.expand(new - ((nt + 1) * Lm * Sx + Es2 * Mm - Eo2 * mm)) == 0, 'DEAD: chain closed form (step)')
# the stop bounds of lib/deadparts.stops = the same-sign statements (PREM-SIDED, U-DIAG, sublinearity): larger side +w at even tau - 1
for tauodd in (0, 1):
    Xs_, Ps_ = 1 + D.R0, 1 + D.R1
    got = D.stops(D.A2, D.B2, Xs_, Ps_, tauodd)
    ev_ = bool(tauodd)
    want = [(D.A2 - D.B2) * (Xs_ if ev_ else Xs_ - 1) + D.B2 * (Ps_ - 1) + D.A2, (D.A2 - D.B2) * (Xs_ - 1 if ev_ else Xs_) + D.B2 * (Ps_ - 1) - D.B2]
    check(got == want, f'DEAD: stop bounds (tau parity {tauodd})')
check(D.chain0(D.A2, D.B2, D.C2, D.N02, D.R0, D.R1) == D.A2 * D.B2 * (D.R0 - D.R1) + D.C2 * D.R0 - D.N02 * D.R1, 'DEAD: chain statement tau = 0 (G_0 = n_0 (M - m))')
check(D.chain_tau(D.A2, D.B2, D.V, D.C2, D.N02, D.R0, D.R1) == D.A2 * D.B2 * D.V + D.C2 * D.R0 - D.N02 * D.R1, 'DEAD: chain statement tau >= 1 (+M on the parity of T)')
led.append(dict(id='DEAD-BELLMAN', status='ANALYTIC_PROOF', what='G_T(-w) <= max_tau C_tau for w >= 0: first letters G_0 = n_0 (M - m), stops of the '
                'seven X letters, the carrier of ratio -(n + 1) as the chain, the carriers of ratio n - 1 and -1 dominated (t = 1 by '
                'the stop), chain closed form; upper bound, not optimality'))
# cross-check: exact recursion over all letters (dead set and full support) vs the chain bound on explicit paths
Hn = [(sp.lambdify(n, y1), sp.lambdify(n, y2)) for y1, y2 in H0]
HDn = [(sp.lambdify(n, y1), sp.lambdify(n, y2)) for y1, y2 in HD0]
ALLM = [tuple(sp.lambdify(n, e) for e in v) for kd in kinds.values() for v in set(kd)]
Xn = [tuple(sp.lambdify(n, e) for e in v) for v in Xl]
Cn = [tuple(sp.lambdify(n, e) for e in v) for v in Cl0]


def exact(ns, wv):
    dot = lambda y, e: y[0] * e[0] + y[1] * e[1]
    mw = (-wv[0], -wv[1])
    hp = max(dot((f1(ns[0]), f2(ns[0])), wv) for f1, f2 in Hn)
    hm = max(dot((f1(ns[0]), f2(ns[0])), mw) for f1, f2 in Hn)
    gp = max(dot((f1(ns[0]), f2(ns[0])), wv) for f1, f2 in HDn)
    gm = max(dot((f1(ns[0]), f2(ns[0])), mw) for f1, f2 in HDn)
    for nn_ in ns[1:]:
        def st(L_, hpos, hneg, e):
            return max((g(nn_) * hpos if g(nn_) >= 0 else -g(nn_) * hneg) + a_(nn_) * e[0] + b_(nn_) * e[1] for g, a_, b_ in L_)
        nhp, nhm = st(ALLM, hp, hm, wv), st(ALLM, hm, hp, mw)
        ngp = max(st(Xn, hp, hm, wv), st(Cn, gp, gm, wv))
        ngm = max(st(Xn, hm, hp, mw), st(Cn, gm, gp, mw))
        hp, hm, gp, gm = nhp, nhm, ngp, ngm
    return gm


def chain_bound(ns, M_, m_):
    T_ = len(ns) - 1
    X_ = [ns[0] + 1]
    P_ = [ns[0] + 1]
    for t_, nn_ in enumerate(ns[1:], 1):
        X_.append((nn_ + 1) * X_[-1] + (nn_ if t_ % 2 else 0))
        P_.append(P_[-1] * (nn_ + 1))
    best = None
    for tau in range(T_ + 1):
        if tau == 0:
            Dv = ns[0] * (M_ - m_)
        else:
            ev = (tau - 1) % 2 == 0
            Xw, Xmw = (X_[tau - 1], X_[tau - 1] - 1) if ev else (X_[tau - 1] - 1, X_[tau - 1])
            Dv = ns[tau] * max((M_ - m_) * Xw + m_ * (P_[tau - 1] - 1) + M_, (M_ - m_) * Xmw + m_ * (P_[tau - 1] - 1) - m_)
        for s_ in range(tau + 1, T_ + 1):
            Dv = (ns[s_] + 1) * Dv + ns[s_] * (M_ if (T_ - s_) % 2 == 0 else -m_)
        best = Dv if best is None else max(best, Dv)
    return best


rnd = random.Random(11)
for _ in range(400):
    ns = [rnd.randint(1, 5) for _ in range(rnd.randint(1, 8))]
    M_ = rnd.randint(0, 40)
    m_ = rnd.randint(0, M_)
    wv = (M_, m_) if rnd.random() < 0.5 else (m_, M_)
    check(exact(ns, wv) <= chain_bound(ns, M_, m_), f'DEAD cross-check {ns} {wv}')
print(f'DEAD ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- REGION (tau variables)
for todd in (0, 1):
    f0 = U.forms(1 + U.A, 1 + U.B, 1 + U.C, todd)
    f1 = D.cut_forms(1 + U.A, 1 + U.B, 1 + U.C, todd, 1 + U.N0, 1 + U.S0 + U.S1, U.S0, U.S1, U.w, U.one)
    check(all(f0[k] == f1[k] for k in ('Pp', 'Xp', 'Zp', 'z', 'bmd', 'dL1')) and f0['G'] == f1['G'] and f0['beta'] == f1['beta'],
          f'REGION: cut forms = lib/uparts forms (parity {todd})')
    for tauodd in (0, 1):
        f = D.tau_forms(1 + D.A2, 1 + D.B2, 1 + D.C2, todd, tauodd)
        check(f['Pi'] == 1 + f['S0'] + f['S1'], 'REGION: Pi_{1..T} = 1 + S0 + S1 in the tau variables')
        zt = f['z']
        f2 = D.cut_forms(1 + D.A2, 1 + D.B2, 1 + D.C2, todd, f['n0'], f['Pi'], f['S0'], f['S1'], D.w2, D.one2)
        check(zt == f2['z'] and f['G'] == f2['G'] + [zt * zt - f['btau'] * (zt + 1) + f['dtau'], zt - f['btau'], D.w2 * (zt - f['btau']), zt * (zt - f['btau'])],
              f'REGION: tau constraints = cut constraints + Q_tau, z - beta_tau ({todd}, {tauodd})')
Asy = sp.symbols('Asy Bsy Csy N0sy R0sy R1sy Vsy E1sy E2sy wsy', nonnegative=True)


def tosp(p):
    return sp.expand(sum(sp.Rational(int(co.p), int(co.q)) * sp.Mul(*[g ** e for g, e in zip(Asy, m)]) for m, co in zip(p.monoms(), p.coeffs())))


aS, bS, cS, n0S, R0S, R1S, nuS, E1S, E2S = 1 + Asy[0], 1 + Asy[1], 1 + Asy[2], 1 + Asy[3], Asy[4], Asy[5], 1 + Asy[6], Asy[7], Asy[8]
for todd in (0, 1):
    for tauodd in (0, 1):
        f = D.tau_forms(1 + D.A2, 1 + D.B2, 1 + D.C2, todd, tauodd)
        Pim1 = (n0S + 1) * (1 + R0S + R1S)
        dS = R0S + (1 if tauodd else 0)
        Lam = 1 + E1S + E2S
        Mt, Pt = Lam * (aS + 1) * (bS + 1), Lam * (aS + 1) * (bS + 1) * (cS + 1)       # pr(tau + 1, L - 1), pr(tau + 1, L)
        St = (aS + 1) * (bS + 1) * ((cS + 1) * E1S + E2S) + aS * (bS + 1) + bS * (cS + 1)
        check(tosp(f['btau']) == sp.expand(nuS * ((Pim1 - dS) * Mt * (cS + 2) + 2 * dS * Pt) + St), f'REGION: beta_tau from the rule ({todd}, {tauodd})')
        check(tosp(f['dtau']) == sp.expand((2 * nuS * Pim1 + 1) * Mt - 1), f'REGION: delta_tau from the rule ({todd}, {tauodd})')
        Eodd, Eeven = (E1S, E2S) if todd else (E2S, E1S)
        check(tosp(f['S0']) == sp.expand(R0S * (nuS + 1) * Lam + (nuS * Lam if tauodd else 0) + Eodd)
              and tosp(f['S1']) == sp.expand(R1S * (nuS + 1) * Lam + (0 if tauodd else nuS * Lam) + Eeven), 'REGION: S0, S1 by grouping')
rnd = random.Random(13)
ncx = 0
for _ in range(150):
    L = rnd.randint(4, 10)
    ns = [rnd.randint(1, 4) for _ in range(L + 1)]
    T_ = L - 3
    pr = lambda i, j: domains.pr(ns, i, j)
    rl = domains.rule(ns)
    for tau in range(1, T_ + 1):
        r0 = sum(ns[j] * pr(j + 1, tau - 1) for j in range(1, tau) if j % 2 == 1)
        r1 = sum(ns[j] * pr(j + 1, tau - 1) for j in range(1, tau) if j % 2 == 0)
        e1 = sum(ns[j] * pr(j + 1, T_) for j in range(tau + 1, T_ + 1) if (T_ - j) % 2 == 0)
        e2 = sum(ns[j] * pr(j + 1, T_) for j in range(tau + 1, T_ + 1) if (T_ - j) % 2 == 1)
        pt = [ns[L - 2] - 1, ns[L - 1] - 1, ns[L] - 1, ns[0] - 1, r0, r1, ns[tau] - 1, e1, e2, 0]
        ev = lambda p: sum(co * math.prod(x ** e for x, e in zip(pt, m)) for m, co in zip(p.monoms(), p.coeffs()))
        f = D.tau_forms(1 + D.A2, 1 + D.B2, 1 + D.C2, T_ % 2, tau % 2)
        s0 = sum(ns[j] * pr(j + 1, T_) for j in range(1, T_ + 1) if j % 2 == 1)
        s1 = sum(ns[j] * pr(j + 1, T_) for j in range(1, T_ + 1) if j % 2 == 0)
        check(ev(f['btau']) == rl[tau][0] and ev(f['dtau']) == rl[tau][1] and ev(f['S0']) == s0 and ev(f['S1']) == s1
              and ev(f['beta']['L-1']) == rl[L - 1][0] and ev(f['beta']['0']) == rl[0][0] and ev(f['Lam']) == pr(tau + 1, T_)
              and ev(f['Xm1']) == domains.pr(ns, 0, tau - 1) + r0, f'REGION cross-check {ns} tau = {tau}')
        ncx += 1
led.append(dict(id='CPL-REGION', status='ANALYTIC_PROOF', what=f'tau variables: cut forms identical to lib/uparts, Pi = 1 + S0 + S1; beta_tau, '
                f'delta_tau from the rule (grouping as in U-REGION); cross-check on {ncx} (path, tau) pairs'))
print(f'REGION ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- certificates
syms = {'a': a, 'b': b, 'c': c, 'W': W}


def parse(key):
    v = tuple(sp.expand(sp.sympify(s, locals=syms)) for s in key.split('|'))
    check('|'.join(str(e) for e in v) == key, 'CERT: tail key round trip')
    return v


def check_list(F, gens, mult):
    return isinstance(mult, list) and all(0 <= k < len(gens) for k, _, _ in mult) and U.check_mult(F, gens, [tuple(x) for x in mult])


def alive_ok(t, cv):
    doms = U.subdomains()
    plan = [(doms[0], cv['cert'])] if cv.get('dom') == 0 else (list(zip(doms[1:], cv['cert'])) if cv.get('dom') == 'split' and len(cv['cert']) == 27 else None)
    if plan is None:
        return False
    for (nm, fa, fb, fc), cc in plan:
        for todd in (0, 1):
            f = U.forms(fa, fb, fc, todd)
            v = [U.tofl(x, fa, fb, fc, f['fW']) for x in t]
            sf, u1, u2 = v[0:3]
            for row, (sc, k1, k2) in (('K', (v[3], v[4], v[5])), ('P', (v[6], v[8], v[7]))):
                if not U.nonneg(k1):
                    return False
                E = D.alive_E(k1, U.absp(k2), f['fW'], f['Pp'])
                if not check_list(E, U.generators(f['G'], []), cc['E' + row][todd]):
                    return False
                pcs = U.pieces(-u1, -u2, f['Xp'], f['Zp'], f['Pp'], todd)
                if len(cc[row][todd]) != len(pcs):
                    return False
                for (pn, bnd, pc), mult in zip(pcs, cc[row][todd]):
                    if not check_list(sf - bnd + E - U.absp(sc), U.generators(f['G'], pc), mult):
                        return False
    return True


def dead_ok(u, cv0, cv1):
    doms = U.subdomains()
    plan = [(doms[0], cv0['cert'])] if cv0.get('dom') == 0 else (list(zip(doms[1:], cv0['cert'])) if cv0.get('dom') == 'split' and len(cv0['cert']) == 27 else None)
    if plan is None:
        return False
    for (nm, fa, fb, fc), cc in plan:
        for todd in (0, 1):
            f = U.forms(fa, fb, fc, todd)
            sf, u1, u2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
            if not (U.nonneg(u1) and U.nonneg(u2)):
                return False
            Lam = 1 + U.S0 + U.S1
            Es_, Eo_ = (U.S0, U.S1) if todd else (U.S1, U.S0)
            pcs = D.dead_pieces(u1, u2)
            if len(cc[todd]) != len(pcs):
                return False
            for (pn, Mx, mn, pc), mult in zip(pcs, cc[todd]):
                if not check_list(sf - D.chain0(Lam, 1 + U.N0, Es_, Eo_, Mx, mn), U.generators(f['G'], pc), mult):
                    return False
    doms2 = D.subdomains2()
    plan = [(doms2[0], cv1['cert'])] if cv1.get('dom') == 0 else (list(zip(doms2[1:], cv1['cert'])) if cv1.get('dom') == 'split' and len(cv1['cert']) == 27 else None)
    if plan is None:
        return False
    for (nm, fa, fb, fc), cc in plan:
        k = 0
        for todd in (0, 1):
            for tauodd in (0, 1):
                f = D.tau_forms(fa, fb, fc, todd, tauodd)
                sf, u1, u2 = (D.tofl2(x, fa, fb, fc, f['fW']) for x in u)
                if not (U.nonneg(u1) and U.nonneg(u2)):
                    return False
                items = [(pc, Mx, mn, st) for pn, Mx, mn, pc in D.dead_pieces(u1, u2) for st in D.stops(Mx, mn, f['Xm1'], f['Pim1'], tauodd)]
                if len(cc[k]) != len(items):
                    return False
                for (pc, Mx, mn, st), mult in zip(items, cc[k]):
                    if not check_list(sf - D.chain_tau(f['Lam'], f['nu'], st, D.E1, D.E2, Mx, mn), D.generators2(f['G'], pc), mult):
                        return False
                k += 1
    return True


tails = {key: parse(key) for key in cert['tails']}
check(len(tails) == 48, 'CERT: 48 tails in the certificate file')
for key, t in tails.items():
    check(alive_ok(t, cert['tails'][key]['alive']), f'ALIVE: tail {key[:40]}')
led.append(dict(id='CPL-ALIVE', status='ANALYTIC_PROOF', what='the K-alive and P-alive values of the 48 coupled tails are >= 0 (KTERM, '
                'U-PIECES, both parities; certificates checked exactly)'))
print(f'ALIVE ({time.time() - t00:.0f}s)', flush=True)
Us = {}
for key, t in tails.items():
    Us.setdefault('|'.join(str(e) for e in t[0:3]), t[0:3])
check(set(Us) == set(cert['dead']), 'DEADCERT: the dead certificates cover exactly the U parts of the 48 tails')
for ku, u in sorted(Us.items()):
    check(dead_ok(u, cert['dead'][ku]['tau0'], cert['dead'][ku]['tau1']), f'DEADCERT: U part {ku[:40]}')
led.append(dict(id='CPL-DEAD', status='ANALYTIC_PROOF', what=f'dead words: s_f >= C_tau for every stop tier tau, both parities, both orders, '
                f'for the {len(Us)} coupled U parts (DEAD-BELLMAN, CPL-REGION, Q_tau and z >= beta_tau of Theorem 25)'))
print(f'DEADCERT {len(Us)} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- COVERAGE (all products)
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
uc = json.load(gzip.open(os.path.join(R_, 'certificates', 'u_parts_cert.json.gz'), 'rt'))
openU = {k for k, v in uc.items() if v == 'open'}
check(len(openU) == 48 and openU == set(Us), 'COVERAGE: the 48 open U parts of u_parts_cert.json.gz are the U parts of the file')
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
found = {}
nprod = 0
V2 = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        vv = tuple((M2.subs(n, b) * colv).applyfunc(sp.expand))
        if any(e != 0 for e in vv):
            V2.setdefault(vv, []).append((nm, ci))          # every source kept
for vv, srcs in V2.items():
    vm = sp.Matrix(vv)
    for rr, M in Rs.items():
        t = tuple((M.subs(n, a) * vm).applyfunc(sp.expand))
        if all(e == 0 for e in t):
            continue
        nprod += 1
        if '|'.join(str(e) for e in t[0:3]) in openU:
            found.setdefault('|'.join(str(e) for e in t), []).extend([rr, nm, ci] for nm, ci in srcs)
check(nprod == 85440, f'COVERAGE: {nprod} nonzero products')
check(set(found) == set(tails), f'COVERAGE: the tails with a coupled U part are exactly the 48 tails of the file ({len(found)})')
check(all(sorted(found[k]) == sorted(cert['tails'][k]['paths']) for k in found), 'COVERAGE: every generation path recorded')
mir = lambda t: (t[0], t[2], t[1], t[6], t[8], t[7], t[3], t[5], t[4])
keys = {tuple(t) for t in tails.values()}
check(all(mir(t) in keys for t in keys), 'COVERAGE: mirror closed')
check(all(any(e != 0 for e in t[3:6]) and any(e != 0 for e in t[6:9]) for t in keys), 'COVERAGE: K and P rows both nonzero')
check(all(p[1][:2] == 'C0' for k in found for p in found[k]), 'COVERAGE: the single letter is C0 in every path')
npaths = sum(len(v) for v in found.values())
led.append(dict(id='CPL-COVERAGE', status='ANALYTIC_PROOF', what=f'{len(found)} tails ({npaths} generation paths among {nprod} products) carry the 48 '
                'coupled U parts; all are certified (alive K and P rows, dead words); mirror closed, single letter C0'))
print(f'COVERAGE {len(found)} tails, {npaths} paths, {nprod} products ({time.time() - t00:.0f}s)', flush=True)
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_coupled.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
