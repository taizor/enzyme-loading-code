"""v2.14 Priority B: rows C157_e (Proposition S132, kind (e)) and C157_d2 (Proposition S134, exit letters of kind (d)),
independently of code/ (notes/C157_D2.md).

    python3 review/verifiers/verify_exit.py [--workers 2]

Reads research/TIER_LETTER_DATABASE.json, certificates/generator_cones.json, lib/exitd.py, lib/core_d.py, lib/letters.py,
lib/domains.py, lib/transport.py, lib/exact.py; nothing under code/, no pickles, no floating point. Uses the transport lemma
(verify_transport.py: TR-S127, TR-BASE, TR-KAPPA) and the premises S113-WSTAR (W + 1 >= beta_s), S112-S113-LAST,
S99-BOX (the theta box) and S99-GENERATORS (the list (d), (e) of Lemma S99).

SETUP   the 16 last columns with a KP part, their 10 (column, block) parts, x8 = c_kp >= W - n_L + 1; the 12 exit vectors
        from the letter blocks (FC into KU, C1 into PU) equal (W + z1 + v2, z2 - v1, g) and (-z1 - v2, W - z2 + v1, -g),
        and give the kind (e) bound value >= W - b - (b + 2) rho - b (D X_{s-1} + kappa_{s-1}) for |z| <= 1.
CHARTS  the 24 configurations: the segment lemma (0 <= e <= Q - 1; one tier; at least two tiers) symbolically; every
        actual path (random sizes, every j <= L - 3, every s) falls in exactly one non-J1 configuration with integer
        variables >= 0, and the flint quantities equal the direct ones (X chain, P, beta_s = domains.rule); the J1
        configurations are the non-J1 ones at S0 = S1 = 0 (duplicates); theta_s <= 1 on every configuration.
KINDE   C157_e: E W1^2 >= 0 with W + 1 = beta_s + w, every configuration.
D2      C157_d2: for every configuration and (column, block): W1^2 (lead + so rho oth + x2 r') + x8 E W1^2 >= 0 at the worst
        so and end r' (the signs of oth and x2 are fixed; the other choices add nonnegative terms).
Writes review/out/ledger_exit.json.
"""
import json, os, random, sys, time
from multiprocessing import Pool
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import exitd as XD
import core_d as K
import domains

t00 = time.time()
ARGS = sys.argv[1:]
WORKERS = int(ARGS[ARGS.index('--workers') + 1]) if '--workers' in ARGS else 2
led = []
rnd = random.Random(2414)
n, W = K.n, K.W

# ---------------------------------------------------------------- SETUP
cols = XD.columns()
check(len(cols) == 16, f'16 last columns with a KP part, found {len(cols)}')
parts = []
Nn, Ww = sp.symbols('Nn Ww', nonnegative=True)
def pos_nw(e):                                     # >= 0 coefficientwise in n - 1 >= 0 and W - n >= 0
    e = sp.expand(sp.sympify(e).subs({n: 1 + Nn, W: 1 + Nn + Ww}))
    return e == 0 or all(c >= 0 for c in sp.Poly(e, Nn, Ww).coeffs())
for ci, cv in cols:
    x8 = cv[8]
    check(sp.expand(x8 - (W + 1)) in (0, n, -n) and pos_nw(x8 - (W - n + 1)), f'{ci}: x8 = c_kp in W + 1 + {{0, n, -n}}, >= W - n_L + 1')
    for blk in ('U', 'K'):
        xb = cv[0:3] if blk == 'U' else cv[3:6]
        if all(e == 0 for e in xb):
            continue
        lead, oth, x2 = (xb[0], xb[1], xb[2]) if blk == 'U' else (xb[1], xb[0], xb[2])
        for e in (oth, x2):
            check(pos_nw(e) or pos_nw(-e), f'{ci} {blk}: the sign of {e} is fixed')
        parts.append((ci, blk))
check(len(parts) == 10, f'10 (column, block) parts, found {len(parts)}')
db = K.load_db()
S = K.singles(db)
z1, z2 = sp.symbols('z1 z2')
nexit = 0
for nm, (g, v1, v2, B1, B2, rid) in sorted(S.items()):
    if nm[:2] not in ('FC', 'C1') or nm.split(':')[1] in ('00/00', '01/01', '10/10'):
        continue
    out = list((B2 * sp.Matrix([0, 0, 0, 0, 0, 0, z1, z2, 1])).applyfunc(sp.expand))
    if nm[:2] == 'FC':
        want = [W + z1 + v2, z2 - v1, g, 0, 0, 0, 0, 0, 0]
        lead, oth, x2 = want[0], want[1], want[2]
    else:
        want = [0, 0, 0, -z1 - v2, W - z2 + v1, -g, 0, 0, 0]
        lead, oth, x2 = want[4], want[3], want[5]
    check(all(sp.expand(a_ - b_) == 0 for a_, b_ in zip(out, want)), f'{nm}: the exit vector of Lemma S99 item 3')
    for zz in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        sb = {z1: zz[0], z2: zz[1]}
        check(pos_nw(lead.subs(sb) - (W - n)), f'{nm}: lead >= W - n for |z| <= 1')
        check(pos_nw(n + 2 - oth.subs(sb)) and pos_nw(n + 2 + oth.subs(sb)), f'{nm}: |oth| <= n + 2')
    check(pos_nw(n - x2) and pos_nw(n + x2), f'{nm}: |g| <= n')
    nexit += 1
check(nexit == 12, 'the 12 exit letters (6 FC, 6 C1)')
led.append(dict(id='EXIT-SETUP', status='ANALYTIC_PROOF',
                what='16 KP columns (10 U/K parts), x8 >= W - n_L + 1; the 12 exit vectors from the letter blocks; kind (e) bound W - b - (b + 2) rho - b (D X_{s-1} + kappa_{s-1}) for |zeta| <= theta_s <= 1'))
print(f'SETUP ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- CHARTS
CF = XD.configs()
check(len(CF) == 24, '24 configurations')
# segment lemma: one tier (Q, e) = (n + 1, [odd] n); a tier appended keeps 0 <= e <= Q - 1; two last tiers u, v = L - 1
a_, e0, h0, nu, nv = sp.symbols('a_ e0 h0 nu nv', nonnegative=True)
Q0 = e0 + 1 + h0                                   # Q0 - e0 = 1 + h0 >= 1
for par in (0, 1):
    e1_ = (2 + a_) * e0 + (1 + a_ if par else 0); Q1_ = (2 + a_) * Q0
    check(XD_ok := all(c >= 0 for c in sp.Poly(sp.expand(Q1_ - 1 - e1_), a_, e0, h0).coeffs()), 'segment lemma: e <= Q - 1 kept')
for vodd in (1, 0):                                # v = L - 1 of parity vodd, u = L - 2 the other
    nU, nV = 1 + nu, 1 + nv
    eu = (nU + 1) * e0 + (0 if vodd else nU)
    e_ = (nV + 1) * eu + (nV if vodd else 0); Q_ = Q0 * (nU + 1) * (nV + 1)
    g_ = Q_ - 1 - e_
    lo_e, lo_g = (1, 2) if vodd else (2, 1)
    for x in (e_ - lo_e, g_ - lo_g, Q_ - 4):
        check(all(c >= 0 for c in sp.Poly(sp.expand(x), nu, nv, e0, h0).coeffs()), 'segment lemma: at least two tiers')
nreal = 0
seen = set()
def chart(ns, j, s):
    """the configuration and the variable values of an actual path"""
    L = len(ns) - 1
    def seg(a, b):                                  # (Q, e) of tiers a..b (empty: (1, 0))
        Q, e = 1, 0
        for t in range(a, b + 1):
            Q, e = Q * (ns[t] + 1), (ns[t] + 1) * e + (ns[t] if t % 2 else 0)
        return Q, e
    cf = dict(PARAM='II' if s >= j + 2 else 'I', jodd=j % 2, sodd=s % 2, lodd=(L - 1) % 2, J1=False)
    if cf['PARAM'] == 'I':
        cf = dict(PARAM='I', jodd=j % 2, sodd=s % 2, lodd=(L - 1) % 2, s2='one' if s + 1 == L - 1 else 'multi', J1=False)
    v = dict(A=ns[j] - 1, N0=ns[0] - 1, B=ns[s] - 1, C=ns[L] - 1, w=0)
    Qp, ep = seg(1, j - 1)
    v.update(S0=ep, S1=Qp - 1 - ep)
    if cf['PARAM'] == 'II':
        Q1, e1 = seg(j + 2, s - 1)
        v.update(N1=ns[j + 1] - 1, E1=e1, G1=Q1 - 1 - e1)
    else:
        v.update(N1=0, E1=0, G1=0)
    Q2, e2 = seg(s + 1, L - 1)
    if cf['PARAM'] == 'II':
        v.update(E2=e2, G2=Q2 - 1 - e2)
    elif cf['s2'] == 'one':
        v.update(E2=Q2 - 2, G2=0)
        check(e2 == (Q2 - 1 if cf['lodd'] else 0), 'one tier: e2')
    else:
        v.update(E2=e2 - (1 if cf['lodd'] else 2), G2=Q2 - 4 - (e2 - (1 if cf['lodd'] else 2)))
    return cf, v, Q2, e2
for trial in range(400):
    T_ = rnd.randint(5, 10); ns = [rnd.choice([1, 1, 1, 2, 3, 4, 6]) for _ in range(T_)]; L = T_ - 1
    rl = domains.rule(ns)
    for j in range(1, L - 2):
        for s in range(j + 1, L):
            cf, v, Q2, e2 = chart(ns, j, s)
            check(cf in CF and XD.feasible(cf), f'chart: {cf} is one of the 24 configurations and feasible')
            check(all(isinstance(x, int) and x >= 0 for x in v.values()), f'chart: variables >= 0 {v}')
            seen.add(XD.label(cf))
            q = XD.quantities(cf)
            pt = [v[k] for k in XD.NAMES]
            ev = lambda p: int(p(*pt)) if hasattr(p, 'coeffs') else int(p)
            Xch = [None] * L
            Xch[0] = ns[0] + 1
            for t in range(1, L):
                Xch[t] = (ns[t] + 1) * Xch[t - 1] + (ns[t] if t % 2 else 0)
            check(ev(q['Xjm1']) == Xch[j - 1] and ev(q['Xj']) == Xch[j] and ev(q['Xsm1']) == Xch[s - 1] and ev(q['Xs']) == Xch[s]
                  and ev(q['XL']) == Xch[L - 1], 'chart: the X chain')
            check(ev(q['P']) == domains.pr(ns, j + 1, L - 1) and ev(q['Qp']) == domains.pr(ns, j + 1, s - 1), 'chart: products')
            check(ev(q['beta_s']) == rl[s][0], 'chart: beta_s = the rule form of Theorem 25')
            if cf['lodd']:
                check(ev(q['blast']) == 2 * domains.pr(ns, 0, L - 1) + (ns[L] - 1) * Xch[L - 1] - 1, 'chart: beta_L (T odd)')
            nreal += 1
            if j == 1:                               # the J1 configurations: the same point with S0 = S1 = 0
                cfj = dict(cf, J1=True) if cf['jodd'] else None
                if cfj in CF:
                    qj = XD.quantities(cfj)
                    check(all(int(qj[k](*pt)) == ev(q[k]) for k in ('Xj', 'XL', 'beta_s', 'P')), 'J1 = non-J1 at S0 = S1 = 0')
nonj1 = {XD.label(c) for c in CF if not c['J1'] and XD.feasible(c)}
infeas = [XD.label(c) for c in CF if not XD.feasible(c)]
check(len(infeas) == 3, f'three configurations have an impossible parity: {infeas}')
check(seen == nonj1, f'every non-J1 configuration is realized ({len(seen)} of {len(nonj1)})')
# theta_s <= 1: W >= 2 n_L and W >= 2 n_k for the tiers after s (n_k <= Q2 - 1), on W + 1 = beta_s + w
for cf in CF:
    q = XD.quantities(cf)
    W1 = q['beta_s'] + XD.G['w']
    check(XD.nonneg(W1 - 1 - 2 * q['c']) and XD.nonneg(W1 - 1 - 2 * (q['Q2'] - 1)), f'theta_s <= 1: {XD.label(cf)}')
led.append(dict(id='EXIT-CHARTS', status='ANALYTIC_PROOF',
                what=f'24 configurations cover every exit tier s, j + 1 <= s <= L - 1, j <= L - 3 (segment lemma symbolic; 3 configurations with an impossible parity (PARAM I, one tier, L - 1 not of the parity of j); {nreal} actual (path, j, s) regressions; the 8 J1 configurations are duplicates of non-J1 ones at S0 = S1 = 0); theta_s <= 1'))
print(f'CHARTS: {nreal} actual cases, {len(seen)} configurations realized ({time.time() - t00:.0f}s)', flush=True)


# ---------------------------------------------------------------- LASTEVEN: W* + 1 >= beta_main for even T (closes the -1 of S112-S113-LAST)
# Main last form (T even, L - 1 even): beta = G h + n_L (2 e1 + N + 2), delta = (2 n_L + 1) G + 2 n_L f1 (m + 1), with
# G = E_0(0, L - 2), N = n_{L-1}, m = n_{L-2} (odd tier), h = n_L (N + 1) + 1, e1 = E_1(0, L - 1) = (N + 1)((m + 1)(f1 - 1) + m),
# f1 = 1 + E_1(0, L - 3) >= 1. Then beta - delta = n_L (G (N - 1) + 2 N (m + 1) f1 - N) > 0, so the largest root W_main has
# W_main + 1 >= beta (Q(beta - 1) = delta - beta <= 0), and beta = c X_{L-1} + G + c with X_{L-1} = Pi_L + e1.
Gs, Ns, ms, Fs, cs = sp.symbols('Gs Ns ms Fs cs', nonnegative=True)
NN, mm, f1, nL = 1 + Ns, 1 + ms, 1 + Fs, 1 + cs
e1s = (NN + 1) * ((mm + 1) * (f1 - 1) + mm)
bm = Gs * (nL * (NN + 1) + 1) + nL * (2 * e1s + NN + 2)
dm = (2 * nL + 1) * Gs + 2 * nL * f1 * (mm + 1)
check(all(c_ > 0 for c_ in sp.Poly(sp.expand(bm - dm), Gs, Ns, ms, Fs, cs).coeffs()) and sp.expand(bm - dm).subs({Gs: 0, Ns: 0, ms: 0, Fs: 0, cs: 0}) > 0,
      'LASTEVEN: beta_main - delta_main > 0')
PiL = (NN + 1) * Gs + NN + 1 + e1s                   # Pi_L - 1 = E_0(0, L - 1) + E_1(0, L - 1), E_0(0, L - 1) = (N + 1) G + N
check(sp.expand(bm - (nL * (PiL + e1s) + Gs + nL)) == 0, 'LASTEVEN: beta_main = c X_{L-1} + G + c')
def E_(ns, p, a, b):
    return sum(ns[k] * domains.pr(ns, k + 1, b) for k in range(a, b + 1) if k % 2 == p)
for _ in range(2000):
    T_ = rnd.choice([4, 6, 8, 10]); ns = [rnd.choice([1, 1, 2, 3, 7]) for _ in range(T_)]; L = T_ - 1
    G_, e1_, f1_ = E_(ns, 0, 0, L - 2), E_(ns, 1, 0, L - 1), 1 + E_(ns, 1, 0, L - 3)
    check(e1_ == (ns[L - 1] + 1) * ((ns[L - 2] + 1) * (f1_ - 1) + ns[L - 2]), 'LASTEVEN regression: e1')
led.append(dict(id='EXIT-LASTEVEN', status='ANALYTIC_PROOF',
                what='even T: beta_main - delta_main = n_L (G (N - 1) + 2 N (m + 1) f1 - N) > 0, so W* + 1 >= beta_main = c X_{L-1} + G + c (every length)'))

# ---------------------------------------------------------------- DOMAIN: beta_s alone does not suffice for the non-exit test
# Sizes (1, 3, 1, 1, 1, 1), j = 2, s = 3 (T = 6): exact minimum over the kind (d) words (tiers 3, 4; the last non-C0 letter
# not an exit letter, the last non-carrier on tier 3) of the value of the part last-247 (U) and its mirror last-181 (K), with the
# composed similarity of each word, r1 = +-rho and the start box of Lemma S125: negative at W + 1 = beta_s = 112, nonnegative at
# W + 1 = beta_1 = 180 <= W* + 1. (A statement about the domain of the archived test, not a counterexample to Proposition S134.)
from fractions import Fraction as Fq
import itertools as itt
import transport as TRN
def kind_d_min(ns, j, s, W1, ci, blk):
    L = len(ns) - 1; c = ns[L]
    Xc = [ns[0] + 1]
    for t in range(1, L):
        Xc.append((ns[t] + 1) * Xc[-1] + (ns[t] if t % 2 else 0))
    Dv = 1 + Fq(2 * (ns[j] + 1) * Xc[j - 1]) / W1; rho = Dv * Xc[j] / W1
    cv = dict(cols)[ci]
    col = [Fq(int(sp.expand(e).subs({n: c, W: W1 - 1}))) for e in cv]
    sj = Xc[j] - (1 if j % 2 else 0)
    lo0, hi0 = ((-Xc[j] * Dv, sj * Dv) if blk == 'U' else (-sj * Dv, Xc[j] * Dv)) if j % 2 else (-Xc[j] * Dv, Xc[j] * Dv)
    Lt = TRN.letters(); best = None
    for w_ in itt.product(sorted(Lt), repeat=L - 1 - j):
        nc = [j + 1 + i for i, nm in enumerate(w_) if nm not in TRN.CARRIERS]
        n0c = [nm for nm in w_ if nm[:2] != 'C0']
        if not nc or nc[-1] != s or not n0c or n0c[-1][:2] == TRN.EXIT[blk]:
            continue
        G_, V1_, V2_ = Fq(1), Fq(0), Fq(0)
        for t, nm in zip(range(j + 1, L), w_):
            g_, v1_, v2_ = (Fq(int(e.subs(n, ns[t]))) for e in Lt[nm])
            G_, V1_, V2_ = g_ * G_, g_ * V1_ + v1_, g_ * V2_ + v2_
        for r in (lo0, hi0):
            for r1 in (-rho, rho):
                if blk == 'U':
                    v_ = col[0] + col[1] * r1 + col[2] * (G_ * r + V2_ - V1_ * r1)
                else:
                    v_ = col[4] + col[3] * r1 + col[5] * (G_ * r - V1_ + V2_ * r1)
                if best is None or v_ < best[0]:
                    best = (v_, w_)
    return best
ns_ce = [1, 3, 1, 1, 1, 1]
rl_ce = domains.rule(ns_ce)
check([b_ for b_, d_ in rl_ce] == [132, 180, 112, 112, 109], f'DOMAIN: the internal forms {rl_ce}')
for ci_, blk_ in (('last-247', 'U'), ('last-181', 'K')):
    lo_v, lo_w = kind_d_min(ns_ce, 2, 3, Fq(112), ci_, blk_)
    hi_v, hi_w = kind_d_min(ns_ce, 2, 3, Fq(180), ci_, blk_)
    check(lo_v < 0 and hi_v > 0, f'DOMAIN: {ci_} {blk_}: value {lo_v} at W + 1 = 112, {hi_v} at 180')
    check(lo_w == (('C1:00/10', 'C0:10/00') if blk_ == 'U' else ('FC:01/10', 'C0:10/01')), f'DOMAIN: the worst word {lo_w}')
led.append(dict(id='EXIT-DOMAIN', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                what='Proposition S134 text: for (1, 3, 1, 1, 1, 1), j = 2, s = 3 the kind (d) words C1:00/10, C0:10/00 (U) and FC:01/10, C0:10/01 (K) have negative value at W + 1 = beta_s = 112 and positive value at W + 1 = beta_1 = 180 <= W* + 1; the test needs all rule forms'))
print(f'DOMAIN ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- KINDE and D2 (one configuration per task)
def run(cf):
    t0 = time.time()
    q = XD.quantities(cf)
    s = XD.scaled(q, 'beta_s')
    res = dict(label=XD.label(cf), kinde=XD.nonneg(s['Ee']), d2={})
    for e in (s['An'], s['Bn'], s['rW'], s['W1']):
        assert XD.nonneg(e)
    Wf = s['W1'] - 1
    c = q['c']
    cache = {}
    for ci, cv in cols:
        col = [XD.ev(e, c, Wf) for e in cv]
        for blk in ('U', 'K'):
            xb = cv[0:3] if blk == 'U' else cv[3:6]
            if all(e == 0 for e in xb):
                continue
            ix = (0, 1, 2) if blk == 'U' else (4, 3, 5)
            lead, oth, x2 = (col[i] for i in ix)
            so_ = -1 if pos_nw(cv[ix[1]]) else 1          # the worst sign of r1
            lo_end, hi_end = (-s['An'], s['Bn']) if blk == 'U' else (-s['Bn'], s['An'])
            end = lo_end if pos_nw(cv[ix[2]]) else hi_end  # the worst end of r'
            key = str(cv[8])
            if key not in cache:
                cache[key] = col[8] * s['Ee']
            pval = cache[key] + s['W1'] * s['W1'] * lead + so_ * s['rW'] * oth + x2 * end
            res['d2'][f'{ci}:{blk}'] = XD.nonneg(pval)
    res['sec'] = round(time.time() - t0, 1)
    return res


if __name__ == '__main__':
    out = []
    with Pool(WORKERS) as pool:
        for r in pool.imap_unordered(run, CF):
            out.append(r)
            print(f"  {r['label']}: kind (e) {r['kinde']}, d2 {sum(r['d2'].values())} of {len(r['d2'])} ({r['sec']}s, total {time.time() - t00:.0f}s)", flush=True)
    for r in out:
        check(r['kinde'], f"C157_e: E >= 0 fails for {r['label']}")
        check(len(r['d2']) == 10 and all(r['d2'].values()), f"C157_d2 fails for {r['label']}: {[k for k, v in r['d2'].items() if not v]}")
    led.append(dict(id='EXIT-KINDE', status='ANALYTIC_PROOF',
                    what='Proposition S132 (row C157_e): the kind (e) value >= E >= 0 on W + 1 = beta_s + w in all 24 configurations'))
    led.append(dict(id='EXIT-D2', status='ANALYTIC_PROOF',
                    what='Proposition S134, exit letters (row C157_d2): column value on the full transport interval + x8 E >= 0, 24 configurations x 10 (column, block) parts, W + 1 = beta_s + w'))
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    json.dump(led, open(os.path.join(R_, 'out', 'ledger_exit.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
