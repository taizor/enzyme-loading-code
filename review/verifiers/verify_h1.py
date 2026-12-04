"""Verifier for Proposition S59 = (H1) of Proposition S58 for every T >= 4 (v2.13): sub-path monotonicity of the threshold
forms, as identities and coefficientwise inequalities over finitely many symbolic layouts that cover every length.

    python3 review/verifiers/verify_h1.py

Reads research/TIER_LETTER_DATABASE.json, lib/h1.py, lib/domains.py, lib/exact.py; nothing under code/, no floating point.

SETUP (every length, symbolic): the telescoping rule E_0 + E_1 = pr - 1 and the concatenation rule of the parity sums;
d_{k+1} = (n_k + 1) d_k + (-1)^k for d_k = E_1(0, k - 1) + [k odd]; Fact 2 for every block (d_B >= 1, c_B >= d_B, induction
step over one more tier, both parities); fact 3 (the path without its first tier). The block parametrization and the
forms of lib/h1.py are compared with the definitions on explicit sizes (regression, T = 4..13).
COMPARE: every layout L, its path P and the sub-paths without the first and without the last tier; for every pair of forms
of Proposition S58's remark: Delta beta >= 0 and 2 Delta beta - Delta delta >= 0 coefficientwise in the variables a = n - 1
of the explicit tiers and (D, G) of the blocks; and every form has 2 beta - delta - 2 >= 0, so Q(0) < 0 and its largest root
is positive. Layouts: all tiers explicit for T = 4..10; for T >= 10, four explicit tiers at each end and the middle as one
block of >= 2 tiers of either parity (forms of the end tiers), and X1 - tier i - X2 with each X absent, one tier, or a
block of >= 2 tiers of either parity (forms of the middle tiers, T >= 9). Every (T, i) with T >= 4 is covered by one
layout, and every comparison of a pair of forms whose tiers are explicit in it is checked there.
SHORT (T173): the three-tier forms = Theorem S48 item 2; 3 -> 2 tiers by root certificates (some Q_i(a) <= 0, some
q - Q_k >= 0 on W >= 0) for both sub-paths; 2 -> 1 tier; the 17 closed one-tier letters of the database are positive for
W >= 2n - 1 (W = 2n - 1 + s, coefficientwise in n - 1 and s).
Writes review/out/ledger_h1.json.
"""
import itertools, json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import h1
from domains import rule, pr

t00 = time.time()
led = []
rnd = random.Random(2026)

# ---------------------------------------------------------------- SETUP: the block rules for every length
a, x, E0, E1, Pb, D, G = sp.symbols('a x E0 E1 Pb D G', nonnegative=True)
n = 1 + a
for par in (0, 1):                                   # appending one tier of absolute parity par to a range with sums E0, E1, pr Pb
    E = [E0 * (n + 1) + (n if par == 0 else 0), E1 * (n + 1) + (n if par == 1 else 0)]
    check(sp.expand(E[0] + E[1] - (Pb * (n + 1) - 1) - (n + 1) * (E0 + E1 - (Pb - 1))) == 0,
          'telescoping: E_0 + E_1 = pr - 1 is preserved by one more tier')
# d_k = E_1(0, k - 1) + [k odd] satisfies d_{k+1} = (n_k + 1) d_k + (-1)^k
for k in (0, 1):
    d_k = E1 + k
    d_k1 = E1 * (n + 1) + (n if k == 1 else 0) + (1 - k)
    check(sp.expand(d_k1 - ((n + 1) * d_k + (-1) ** k)) == 0, f'd recursion, k = {k} (mod 2)')
# Fact 2 for every block of m >= 2 tiers: d = 1 + D, c - d = 2 + H (D, H >= 0) is kept by one more tier; one tier has d = 1,
# c - d = n - 1 >= 0, and two tiers come from one tier by the step with lam = 1 (which needs only c - d >= 0).
# A block's d_B = A(s + 1, end) = E_{s+1}(B) + [m odd]; the new tier has relative parity m (it is at s + 1 iff m is odd).
for lam in (0, 1):
    for base in ('one', 'many'):
        if base == 'one' and lam == 0:
            continue
        dB = 1 + D if base == 'many' else sp.Integer(1)
        cB = dB + (2 + G if base == 'many' else a)      # here G stands for H >= 0; one tier: c - d = n - 1 = a
        V3 = (a, x, D, G)
        nn_ = 1 + x                                      # the new tier
        Es1 = dB - lam
        Es1n = Es1 * (nn_ + 1) + (nn_ if lam == 1 else 0)
        dn = Es1n + (1 - lam)
        Pn = (cB + dB) * (nn_ + 1)
        check(h1.nonneg(dn - 1, V3) and h1.nonneg(Pn - 2 * dn - 2, V3), f'Fact 2 induction step ({base}, length parity {lam})')
# the block parametrization: d_B = A(s + 1, end) obeys A(r, K + 1) = (n_{K+1} + 1) A(r, K) + (-1)^{K - r} (one more product
# factor and one more term), with K - r = m - 2 for a block of m tiers; E_{s+1}(B) + [m odd] obeys the same recursion
# (concatenation rule) and both are 1 for one tier (E_{s+1} = 0, m odd): so d_B = E_{s+1}(B) + [m odd] for every block
for lam in (0, 1):
    dd = sp.Symbol('dd', nonnegative=True)
    viaE = (dd - lam) * (n + 1) + (n if lam == 1 else 0) + (1 - lam)
    check(sp.expand(viaE - ((n + 1) * dd + (-1) ** lam)) == 0, f'block: d_B = E_(s+1)(B) + [m odd] (length parity {lam})')
# regression: forms of lib/h1.py against the definitions, and blocks built from actual tiers
def alt(ns, r, K):
    return sum((-1) ** (s - r) * pr(ns, s, K) for s in range(r, K + 2))
nreg = 0
for T in range(4, 14):
    for _ in range(12):
        ns = [rnd.randint(1, 6) for _ in range(T)]
        F = h1.Path([('t', v - 1) for v in ns]).forms(); R = rule(ns)
        check(all((int(F[i][0]), int(F[i][1])) == R[i] for i in range(T - 1)), f'forms = Theorem 25 at {ns}')
        if T >= 11:
            a_ = rnd.randint(4, T - 7)
            b_ = rnd.randint(a_ + 1, T - 5)
            dB = alt(ns, a_ + 1, b_); cB = pr(ns, a_, b_) - dB
            check(dB >= 1 and cB - dB >= 2, f'Fact 2 at {ns}')
            Fb = h1.Path([('t', v - 1) for v in ns[:a_]] + [('b', dB - 1, cB - dB - 2, (b_ - a_ + 1) % 2)] + [('t', v - 1) for v in ns[b_ + 1:]]).forms()
            for k, v in Fb.items():
                kk = k if isinstance(k, str) or k < a_ else k + (b_ - a_)
                check((int(v[0]), int(v[1])) == (int(F[kk][0]), int(F[kk][1])), f'block layout = explicit path at {ns}')
        nreg += 1
# the last forms of lib/h1.py against independent sum definitions (Theorem 25, as stated), explicit sizes
def last_def(ns):
    T = len(ns); L = T - 1; c = ns[L]
    if T % 2 == 1:
        e = sum(ns[s_] * pr(ns, s_ + 1, L - 1) for s_ in range(1, L, 2))
        return [(ns[0] * pr(ns, 1, L) + c * (2 * e + 1) + sum(ns[j] * pr(ns, j + 1, L) for j in range(2, L - 1, 2)),
                 sum(ns[j] * pr(ns, j + 1, L - 1) for j in range(0, L - 1, 2)))]
    G_ = sum(ns[j] * pr(ns, j + 1, L - 2) for j in range(0, L - 2, 2)); ep = sum(ns[j] * pr(ns, j + 1, L - 1) for j in range(1, L - 1, 2))
    h_ = c * (ns[L - 1] + 1) + 1; fp = 1 + sum(ns[j] * pr(ns, j + 1, L - 3) for j in range(1, L - 3, 2))
    e2 = ns[1] * pr(ns, 2, L - 1) + sum(ns[j] * pr(ns, j + 1, L - 1) for j in range(2, L, 2))
    return [(G_ * h_ + c * (2 * ep + ns[L - 1] + 2), (2 * c + 1) * G_ + 2 * c * fp * (ns[L - 2] + 1)),
            (ns[0] * ns[1] * pr(ns, 2, L) + c * (2 * e2 + 1) + sum(ns[j] * pr(ns, j + 1, L) for j in range(3, L - 1, 2)),
             (ns[L - 1] + 1) * (ns[0] * ns[1] * pr(ns, 2, L - 2) + sum(ns[j] * pr(ns, j + 1, L - 2) for j in range(3, L - 1, 2))))]
for T in range(4, 14):
    for _ in range(8):
        ns = [rnd.randint(1, 6) for _ in range(T)]
        F = h1.Path([('t', v - 1) for v in ns]).forms()
        got = [F['L']] + ([F['L+1']] if T % 2 == 0 else [])
        check([(int(b), int(d)) for b, d in got] == last_def(ns), f'last forms = Theorem 25 at {ns}')
        nreg += 1
led.append(dict(id='H1-SETUP', status='ANALYTIC_PROOF', what=f'block rules (telescoping, concatenation, d recursion, Fact 2) symbolic for every length; forms and block layouts = definitions at {nreg} sizes'))
print(f'SETUP passed ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- COMPARE
def layouts():
    tv = lambda name: ('t', sp.Symbol(name, nonnegative=True))
    for T in range(4, 11):                           # all explicit
        yield f'T={T}', [tv(f'a{k}') for k in range(T)]
    head = [tv(f'h{k}') for k in range(4)]
    tail = [tv(f't{k}') for k in range(4)]
    blk = lambda name, lam: ('b', sp.Symbol('D' + name, nonnegative=True), sp.Symbol('H' + name, nonnegative=True), lam)
    opt = lambda name: [[], [tv('s' + name)], [blk(name, 0)], [blk(name, 1)]]   # absent, one tier, >= 2 tiers of either parity
    for lam in (0, 1):                               # middle >= 2 tiers: T >= 10, forms of the end tiers
        yield f'H4 B{lam} T4', head + [blk('m', lam)] + tail
    for x1, x2 in itertools.product(range(4), repeat=2):   # T >= 9, forms of a middle tier
        segs = head + opt('1')[x1] + [tv('ai')] + opt('2')[x2] + tail
        yield f'H4 X{x1} i X{x2} T4', segs


def coverage(Tmax=40):
    """every (T, i) with 4 <= T <= Tmax has a layout with tier i explicit (block lengths >= 2 realize the parity)"""
    lens = {}                                        # layout name -> set of (T, i) it realizes
    for name, segs in layouts():
        opts = [[0]]                                 # per segment: possible lengths
        for sg in segs:
            opts.append([1] if sg[0] == 't' else [m for m in range(2, Tmax) if m % 2 == sg[3]])
        out = set()
        def rec(k, tot, pos, acc):
            if tot > Tmax:
                return
            if k == len(segs):
                for p in acc:
                    out.add((tot, p))
                return
            for m in opts[k + 1]:
                rec(k + 1, tot + m, pos + m, acc + ([pos] if segs[k][0] == 't' else []))
        rec(0, 0, 0, [])
        lens[name] = out
    need = {(T, i) for T in range(4, Tmax + 1) for i in range(T)}
    got = set().union(*lens.values())
    return need - got


def syms(path):
    out = []
    for s in path.segs:
        out += [s[1]] if s[0] == 't' else [s[1], s[2]]
    return tuple(out)


def cmp(full, sub, tag, V):
    db, dd = full[0] - sub[0], full[1] - sub[1]
    check(h1.nonneg(db, V), f'{tag}: Delta beta >= 0')
    check(h1.nonneg(2 * db - dd, V), f'{tag}: 2 Delta beta - Delta delta >= 0')


# ---------------------------------------------------------------- S112W: the lower bounds of W* from the last forms, every length
# odd T: beta_L - delta_L >= 0 and beta_L - n_L X_{L-1} >= 0, so at the largest root r of Q_L, (r + 1)(r + 1 - beta_L) =
# beta_L - delta_L >= 0 gives r + 1 >= beta_L >= n_L X_{L-1}. even T (main form): Q(s - 1) <= 0 at s = n_L X_{L-1}, so
# r + 1 >= s; then (r + 1)(r + 1 - beta) = beta - delta >= -(r + 1) by delta - beta <= n_L X_{L-1} <= r + 1
# (notes/S112_INEQUALITY.md), so r + 1 >= beta - 1. X_{L-1} = pr(0, L - 1) + E_1(0, L - 1) (notes/DOMAIN_LEMMA.md).
nw = 0
for name, segs in list(layouts())[:9]:            # all explicit T = 4..10 and the two end layouts (last forms only)
    P = h1.Path(segs); V = syms(P); K = P.K
    nL = P.n(K - 1)
    X = P.pr(0, K - 2) + P.E(1, 0, K - 2)
    be, de = P.forms()['L']
    if P.lenpar == 1:
        check(h1.nonneg(be - de, V) and h1.nonneg(be - nL * X, V), f'S112W {name}: beta_L >= delta_L and beta_L >= n_L X_{{L-1}}')
    else:
        sv = nL * X
        check(h1.nonneg(-((sv) ** 2 - be * (sv + 1) + de), V), f'S112W {name}: Q(n_L X_{{L-1}} - 1) <= 0 (main form)')
        check(h1.nonneg(nL * X - (de - be), V), f'S112W {name}: delta - beta <= n_L X_{{L-1}}')
    nw += 1
led.append(dict(id='H1-S112W', status='ANALYTIC_PROOF', what=f'Lemma S112 / Proposition S113 lower bounds for every length: odd T, W* + 1 >= beta_L >= n_L X_(L-1); even T, W* + 1 >= n_L X_(L-1) and >= beta - 1 ({nw} layouts)'))
print(f'S112W passed ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- T173: the short paths (3 -> 2 -> 1 tiers; closed one-tier problems)
# premises (paper): the two-tier law W*(m0, m1) = max(a, r) (Theorem 38) with a = m1 (m0 + 2) - 1 and r the largest root of
# q = W^2 - b W - c, b = m0 (m1 + 2) - 2, c = 2 m0 (m1 + 1) - 1; the one-tier threshold 2 n - 1; the three-tier forms are
# those of Theorem 25 for T = 3 (Theorem S48, item 2; equal coefficients checked here)
A0, A1, A2, w = sp.symbols('A0 A1 A2 w', nonnegative=True)
Wv = sp.Symbol('W')
P3 = h1.Path([('t', A0), ('t', A1), ('t', A2)])
F3 = P3.forms()
N0, N1, N2 = 1 + A0, 1 + A1, 1 + A2
b48 = [N0*N1*N2 + 2*N0*N1 + N0*N2 + 2*N0 + N1*N2 + N1 - 2, N0*N1*N2 + 2*N0*N1 + 2*N1*N2 + 2*N1 - 2, N0*N1*N2 + N0*N1 + N0*N2 + N0 + 2*N1*N2 + N2 - 2]
c48 = [2*N0*N1*N2 + 2*N0*N1 + 2*N0*N2 + 2*N0 + 2*N1*N2 + N1 - 1, 2*N0*N1*N2 + 2*N0*N1 + 4*N1*N2 + 2*N1 - 1, 2*N0*N1*N2 + N0*N1 + 2*N0*N2 + N0 + 4*N1*N2 + 2*N2 - 1]
for k, key in enumerate((0, 1, 'L')):
    be, de = F3[key]
    check(sp.expand(be - 2 - b48[k]) == 0 and sp.expand(2 * be - de - 1 - c48[k]) == 0, f'T173: the three-tier form {k} = Theorem S48 item 2')
Q3 = [sp.expand((Wv + 1) ** 2 - be * (Wv + 2) + de) for be, de in F3.values()]
V3 = (A0, A1, A2, w)
for name, (m0, m1) in (('(n0, n1)', (N0, N1)), ('(n1, n2)', (N1, N2))):
    aa = m1 * (m0 + 2) - 1; bb = m0 * (m1 + 2) - 2; cc = 2 * m0 * (m1 + 1) - 1
    q = Wv ** 2 - bb * Wv - cc
    ra = [i for i, Qi in enumerate(Q3) if h1.nonneg(-Qi.subs(Wv, aa), V3)]
    rr = [i for i, Qi in enumerate(Q3) if h1.nonneg((q - Qi).subs(Wv, w), V3)]
    check(bool(ra) and bool(rr) and h1.nonneg(cc - 1, V3), f'T173: 3 -> 2 tiers, sub-path {name}: some Q_i(a) <= 0 {ra}, some q - Q_k >= 0 on W >= 0 {rr}, c > 0')
m0, m1 = N0, N1
check(h1.nonneg(m1 * (m0 + 2) - 1 - (2 * m1 - 1), V3) and h1.nonneg(m0 * (m1 + 2) - 2 - (2 * m0 - 1), V3),
      'T173: 2 -> 1 tier: a >= 2 n_1 - 1 and r > b >= 2 n_0 - 1')
db_ = json.load(open(os.path.join(R_, 'research', 'TIER_LETTER_DATABASE.json')))
bb_, ss_ = sp.symbols('bb ss', nonnegative=True)
cnt = 0
for L_ in db_['types']['first']:
    for si, so, poly in L_['entries']:
        if si == '001001' and so == '111111':
            e = sum(cf * (2 * (1 + bb_) - 1 + ss_) ** dW * (1 + bb_) ** dn for dW, dn, cf in poly)
            pe = sp.Poly(sp.expand(e), bb_, ss_)
            check(all(cf > 0 for cf in pe.coeffs()), f'T173: closed one-tier letter {L_["id"]} positive for W >= 2n - 1')
            cnt += 1
check(cnt == 17, f'T173: 17 first letters with an INIT -> FINAL entry ({cnt})')
led.append(dict(id='H1-SHORT', status='ANALYTIC_PROOF', what='T173: 3 -> 2 tiers (both sub-paths) and 2 -> 1 tier for every size; the 17 closed one-tier letters positive for W >= 2n - 1 (letter database, every n)'))
print(f'T173 passed ({time.time() - t00:.0f}s)', flush=True)
check(not coverage(), 'coverage: every (T, i) with T <= 40 has a layout with tier i explicit')
ncmp = nlay = 0
fams = {}
for name, segs in layouts():
    P = h1.Path(segs); V = syms(P)
    F = P.forms()
    for k, (b, d) in F.items():
        check(h1.nonneg(2 * b - d - 2, V), f'{name} form {k}: 2 beta - delta - 2 >= 0 (Q(0) < 0)')
    K = P.K
    # last tier dropped
    Sl = h1.Path(segs[:-1]); Fl = Sl.forms()
    for k, v in Fl.items():
        if isinstance(k, int):
            cmp(F[k], v, f'{name} (A) last dropped, form {k}', V); fams['A'] = fams.get('A', 0) + 1
        elif k == 'L':                                # index L' = L - 1 = segment K - 2 (explicit)
            cmp(F[K - 2], v, f'{name} (C) last dropped, last form', V); fams['C'] = fams.get('C', 0) + 1
        else:                                         # 'L+1': index L, the full path's last form
            cmp(F['L'], v, f'{name} (E) last dropped, extra form', V); fams['E'] = fams.get('E', 0) + 1
        ncmp += 1
    # first tier dropped: sub form k -> full form k + 1
    Sf = h1.Path(segs[1:]); Ff = Sf.forms()
    for k, v in Ff.items():
        if isinstance(k, int):
            tgt = F[k + 1] if k + 1 <= K - 2 else F['L']
            cmp(tgt, v, f'{name} (B) first dropped, form {k}', V); fams['B'] = fams.get('B', 0) + 1
        elif k == 'L':
            cmp(F['L'], v, f'{name} (D) first dropped, last form', V); fams['D'] = fams.get('D', 0) + 1
        else:
            cmp(F['L'], v, f'{name} (E) first dropped, extra form', V); fams['E1'] = fams.get('E1', 0) + 1
        ncmp += 1
    nlay += 1
    print(f'  {name}: {len(F)} forms, comparisons so far {ncmp} ({time.time() - t00:.0f}s)', flush=True)
led.append(dict(id='H1-COMPARE', status='ANALYTIC_PROOF',
                what=f'Proposition S59 for every T >= 4: {nlay} layouts, {ncmp} comparisons {fams}, Delta beta >= 0 and 2 Delta beta - Delta delta >= 0 coefficientwise; every form has a positive largest root'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_h1.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
