"""v2.15: the threshold lemma (notes/WLEMMA.md), independently of code/.

    python3 review/verifiers/verify_wlemma.py

Lemma. Let 1 <= j <= L - 3, j < s <= L - 1, h the first largest tier of 0..j, n_x = n_h if n_h >= n_s and n_x = n_s
otherwise (x = h or s), Z = X_{L-1} - Q3 (X_{s-1} - 1), Z' = Z - [T even], R = (n_L + 1) Z' + 2 (n_j + 1) X_{j-1}. Then
    n_L = 1:              beta_x >= R;
    2 <= n_L <= n_x - 1:  beta_x >= R;
    n_L >= n_x:           max(beta_h, beta_s, beta_last) >= R,
where beta_last is the last form beta_L (T odd) or beta_main (T even). Hence W* + 1 >= R.

Reads lib/wlemma.py, lib/domains.py, lib/exact.py; nothing under code/.
CHARTS  n_h = 1 (h = 0; R2 of ones), n_h = 2 (P of ones), n_h >= 3 (P, R2 bounded segments); P = tiers 0..h-1 (sizes
        <= n_h - 1), R2 = h+1..j-1 (sizes <= n_h), n_j <= n_h, middle j+1..s-1 and S2 = s+1..L-1 any (with the START
        bounds), all parities; the regions of verify_charts.py (CH-SEG, CH-START, CH-REGION, CH-ONES) by their vertices and
        rays; n_j, n_s and one-tier sizes at the ends of their intervals.
AFFINE  every form and R are affine in the offsets of each segment and in n_j, n_s, n_L (generic symbolic paths), so the
        vertex charts are exact for nonnegativity.
REGIONS A (n_L = 1) and B (2 <= n_L <= n_x - 1, ends of the interval) by coefficient tests; C (n_L = n_x + C) by a
        branch-and-bound on (n_s, C, segment parameters) whose leaves are a form with nonnegative coefficients or a two-form
        certificate lambda_a f_a + lambda_b f_b >= 0 that cancels one variable (lambda >= 0 its slopes).
LASTEVEN for T even, (2 Pi_L - X_{L-1})/(n_{L-1} + 1) >= 2 Pi_s (n_s + 1) - X_s (S2 nonempty) and = 2 Pi_s - X_{s-1} (S2 empty).
REGRESS the Path formulas against domains.rule, and the lemma on random paths.
Writes review/out/ledger_wlemma.json.
"""
import itertools, json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import flint
from exact import check
from wlemma import Path, nonneg, seg_regions
import domains

t00 = time.time()
led = []
NAMES = ('M', 'SP', 'TP', 'SR', 'TR', 'SM', 'TM', 'SS', 'TS', 'B', 'C')
ctx = flint.fmpz_mpoly_ctx.get(NAMES, 'lex')
g = dict(zip(NAMES, ctx.gens()))
one = ctx.from_dict({(0,) * len(NAMES): 1})


def charts(mode, region):
    m = {'m1': 1 + 0 * g['M'], 'm2': 2 + 0 * g['M'], 'm3': 3 + g['M']}[mode]
    mP = m - 1
    for hpar, jpar, spar, lpar in itertools.product((0, 1), repeat=4):
        for hpos in ('hj', 'hlt'):
            if hpos == 'hj' and hpar != jpar:
                continue
            for Pk in {'m1': ('empty',), 'm2': ('empty', 'one', 'ones'), 'm3': ('empty', 'one', 'cone')}[mode]:
                if (Pk == 'empty') != (hpar == 0 and True) and Pk == 'empty':
                    continue
                if Pk == 'empty' and hpar != 0:
                    continue
                if Pk == 'one' and hpar != 1:
                    continue
                if Pk in ('ones', 'cone') and hpar == 1 and False:
                    continue
                if hpos == 'hj' and Pk == 'empty':
                    continue
                for R2k in (('empty', 'one', 'ones' if mode == 'm1' else 'cone') if hpos == 'hlt' else (None,)):
                    if R2k == 'empty' and jpar == hpar:
                        continue
                    if R2k == 'one' and jpar != hpar:
                        continue
                    for Mk, Sk in (('empty', 'free1'), ('free1', 'free1'), ('free1', 'empty')):
                        if Sk == 'empty' and spar != lpar:
                            continue
                        if Mk == 'empty' and spar == jpar:
                            continue
                        for case in ('H', 'S'):
                            if region == 'B' and case == 'H' and mode != 'm3':
                                continue
                            if case == 'H':
                                bvs = (one, m)
                            elif region == 'B':
                                bvs = (((3 if mode != 'm3' else m + 1)) + g['B'],)
                            else:
                                bvs = (m + 1 + g['B'],)
                            for Pv in seg_regions(mP, False, (hpar - 1) % 2 == 1, Pk, g['SP'], g['TP']):
                                for R2v in (seg_regions(m, hpar == 0, (jpar - 1) % 2 == 1, R2k, g['SR'], g['TR']) if R2k else [None]):
                                    for av in ((one, m) if hpos == 'hlt' else (None,)):
                                        for Mv in seg_regions(m, jpar == 0, (spar - 1) % 2 == 1, Mk, g['SM'], g['TM']):
                                            for Sv in seg_regions(m, spar == 0, lpar == 1, Sk, g['SS'], g['TS']):
                                                for bv in bvs:
                                                    yield dict(m=m, hpar=hpar, jpar=jpar, spar=spar, lpar=lpar, hpos=hpos, Pk=Pk, R2k=R2k,
                                                               Mk=Mk, Sk=Sk, case=case, Pv=Pv, R2v=R2v, av=av, Mv=Mv, Sv=Sv, bv=bv)


def forms(ch, c):
    items = []
    if ch['Pk'] != 'empty':
        items.append(('g', 'P', ch['Pv'][1], ch['Pv'][2]))
    items.append(('t', 'h', ch['hpar'], ch['m']))
    if ch['hpos'] == 'hlt':
        if ch['R2k'] != 'empty':
            items.append(('g', 'R2', ch['R2v'][1], ch['R2v'][2]))
        items.append(('t', 'j', ch['jpar'], ch['av']))
    if ch['Mk'] != 'empty':
        items.append(('g', 'Mid', ch['Mv'][1], ch['Mv'][2]))
    items.append(('t', 's', ch['spar'], ch['bv']))
    if ch['Sk'] != 'empty':
        items.append(('g', 'S2', ch['Sv'][1], ch['Sv'][2]))
    P = Path(ctx, items, ch['lpar'], c)
    R = P.R(j='j' if ch['hpos'] == 'hlt' else 'h', s='s')
    ts = P.t['s']
    if ch['lpar']:
        bl = P.last()
    else:
        bl = c * P.XL + c - 1 + ((2 * ts['Pi'] - ts['Xm1']) if ch['Sk'] == 'empty' else (2 * ts['Pi'] * (ts['n'] + 1) - ts['X']))
    return dict(h=P.beta('h') - R, s=P.beta('s') - R, L=bl - R)


def certify(fd):
    for k in ('h', 's', 'L'):
        if nonneg(fd[k]):
            return f'form {k}'
    for var in ('C', 'B', 'SS', 'TS', 'SR', 'TR', 'SM', 'TM'):
        iv = NAMES.index(var)
        for a_, b_ in itertools.permutations(('h', 's', 'L'), 2):
            if fd[a_].degrees()[iv] > 1 or fd[b_].degrees()[iv] > 1:
                continue
            Ka, Kb = fd[a_].derivative(var), fd[b_].derivative(var)
            if Kb.is_zero():
                continue
            a0, b0 = fd[a_].subs({var: 0}), fd[b_].subs({var: 0})
            lam = Kb - Ka              # lambda_a + lambda_b: positive everywhere (nonnegative coefficients, constant term > 0)
            if nonneg(-Ka) and nonneg(Kb) and int(lam.subs({v_: 0 for v_ in NAMES}).coeffs()[0] if not lam.subs({v_: 0 for v_ in NAMES}).is_zero() else 0) > 0 \
                    and nonneg(Kb * a0 - Ka * b0):
                return f'pair {a_},{b_} cancelling {var}'
    return None


def bb(fd, depth, path, leaves):
    how = certify(fd)
    if how:
        leaves.append((tuple(path), how))
        return True
    if depth > 14:
        return False
    for var in ('B', 'C', 'SS', 'TS', 'SR', 'TR', 'SM', 'TM'):
        iv = NAMES.index(var)
        if any(p.degrees()[iv] > 0 for p in fd.values()):
            break
    else:
        return False
    gens = list(ctx.gens()); gens[iv] = g[var] + 1
    f0 = {k: p.subs({var: 0}) for k, p in fd.items()}
    f1 = {k: p.compose(*gens) for k, p in fd.items()}
    return bb(f0, depth + 1, path + [f'{var}=0'], leaves) and bb(f1, depth + 1, path + [f'{var}>=1'], leaves)


# ---------------------------------------------------------------- AFFINE
AN = ('eP', 'gP', 'eR', 'gR', 'eM', 'gM', 'eS', 'gS', 'a', 'b', 'c', 'mh')
actx = flint.fmpz_mpoly_ctx.get(AN, 'lex'); ag = dict(zip(AN, actx.gens()))
naff = 0
for hpar, jpar, spar, lpar in itertools.product((0, 1), repeat=4):
    items = [('g', 'P', ag['eP'], ag['gP']), ('t', 'h', hpar, ag['mh']), ('g', 'R2', ag['eR'], ag['gR']), ('t', 'j', jpar, ag['a']),
             ('g', 'Mid', ag['eM'], ag['gM']), ('t', 's', spar, ag['b']), ('g', 'S2', ag['eS'], ag['gS'])]
    P = Path(actx, items, lpar, ag['c'])
    R = P.R()
    ts = P.t['s']
    bl = P.last() if lpar else ag['c'] * P.XL + ag['c'] - 1 + 2 * ts['Pi'] * (ts['n'] + 1) - ts['X']
    for f in (P.beta('h') - R, P.beta('s') - R, bl - R):
        for pair in (('eP', 'gP'), ('eR', 'gR'), ('eM', 'gM'), ('eS', 'gS')):
            idx = [AN.index(x) for x in pair]
            check(max((sum(mo[i] for i in idx) for mo in f.monoms()), default=0) <= 1, f'AFFINE: degree in the segment {pair}')
        for v_ in ('a', 'b', 'c'):
            check(f.degrees()[AN.index(v_)] <= 1, f'AFFINE: degree in {v_}')
        naff += 1
led.append(dict(id='WL-AFFINE', status='ANALYTIC_PROOF', what=f'the forms beta_h, beta_s, beta_last and R are affine in each segment and in n_j, n_s, n_L ({naff} layouts x forms)'))
print(f'AFFINE: {naff} ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- REGIONS
cnt = {}
leaves_tot = 0
for mode in ('m1', 'm2', 'm3'):
    for ch in charts(mode, 'A'):
        f = forms(ch, 1 + 0 * one)
        check(nonneg(f['h' if ch['case'] == 'H' else 's']), f'region A {mode} {ch["case"]}')
        cnt[('A', mode)] = cnt.get(('A', mode), 0) + 1
    for ch in charts(mode, 'B'):
        nx = ch['m'] if ch['case'] == 'H' else ch['bv']
        for c in (2 + 0 * one, nx - 1):
            f = forms(ch, c)
            check(nonneg(f['h' if ch['case'] == 'H' else 's']), f'region B {mode} {ch["case"]}')
        cnt[('B', mode)] = cnt.get(('B', mode), 0) + 1
    for ch in charts(mode, 'C'):
        nx = ch['m'] if ch['case'] == 'H' else ch['bv']
        leaves = []
        check(bb(forms(ch, nx + g['C']), 0, [], leaves), f'region C {mode} {ch["case"]} {ch["hpos"]} {ch["Pk"]} {ch["R2k"]} {ch["Mk"]} {ch["Sk"]}')
        leaves_tot += len(leaves)
        cnt[('C', mode)] = cnt.get(('C', mode), 0) + 1
    print(f'REGIONS {mode}: {cnt} ({time.time() - t00:.0f}s)', flush=True)
tot = sum(cnt.values())
led.append(dict(id='WL-REGIONS', status='ANALYTIC_PROOF',
                what=f'threshold lemma: {tot} charts (A: n_L = 1, B: 2 <= n_L < n_x, C: n_L >= n_x with {leaves_tot} branch-and-bound leaves)'))

# ---------------------------------------------------------------- LASTEVEN quotient bound and REGRESS
rnd = random.Random(1505)
def E(ns, p, a, b):
    return sum(ns[k] * domains.pr(ns, k + 1, b) for k in range(a, b + 1) if k % 2 == p)
nreg = 0
for trial in range(3000):
    T_ = rnd.randint(5, 11); ns = [rnd.choice([1, 1, 1, 2, 2, 3, 5, 9]) for _ in range(T_)]; L = T_ - 1; c = ns[L]
    rl = domains.rule(ns)
    Xc = [ns[0] + 1]
    for t in range(1, L):
        Xc.append((ns[t] + 1) * Xc[-1] + (ns[t] if t % 2 else 0))
    PiL = domains.pr(ns, 0, L - 1)
    bl = 2 * PiL + (c - 1) * Xc[L - 1] - 1 if (L - 1) % 2 else c * Xc[L - 1] + E(ns, 0, 0, L - 2) + c
    for j in range(1, L - 2):
        h = max(range(j + 1), key=lambda i: (ns[i], -i))
        for s in range(j + 1, L):
            Q3 = domains.pr(ns, s + 1, L - 1); Z = Xc[L - 1] - Q3 * (Xc[s - 1] - 1); Zp = Z - (0 if (L - 1) % 2 else 1)
            R = (c + 1) * Zp + 2 * (ns[j] + 1) * Xc[j - 1]
            check(max(rl[h][0], rl[s][0], bl) >= R, f'REGRESS lemma {ns} {j} {s}')
            if (L - 1) % 2 == 0:
                q = (2 * PiL - Xc[L - 1]) // (ns[L - 1] + 1)
                check((2 * PiL - Xc[L - 1]) % (ns[L - 1] + 1) == 0 and q == E(ns, 0, 0, L - 2) + 1, 'LASTEVEN: G + 1')
                Pis = domains.pr(ns, 0, s - 1)
                check(q >= (2 * Pis * (ns[s] + 1) - Xc[s] if s < L - 1 else 2 * Pis - Xc[s - 1]), 'LASTEVEN: quotient bound')
                if s == L - 1:
                    check(q == 2 * Pis - Xc[s - 1], 'LASTEVEN: S2 empty, exact')
            nreg += 1
    # Path formulas against domains.rule: segments as actual offsets
    ctx1 = flint.fmpz_mpoly_ctx.get(('z',), 'lex'); z1 = ctx1.gens()[0]
    j = rnd.randint(1, L - 3); s = rnd.randint(j + 1, L - 1)
    def segp(a, b):
        e_, g_ = 0, 0
        for t in range(a, b + 1):
            e_, g_ = ((ns[t] + 1) * e_ + ns[t], (ns[t] + 1) * g_) if t % 2 else ((ns[t] + 1) * e_, (ns[t] + 1) * g_ + ns[t])
        return e_ + 0 * z1, g_ + 0 * z1
    items = [('g', 'P', *segp(0, j - 1)), ('t', 'j', j % 2, ns[j] + 0 * z1), ('g', 'M', *segp(j + 1, s - 1)),
             ('t', 's', s % 2, ns[s] + 0 * z1), ('g', 'S2', *segp(s + 1, L - 1))]
    P = Path(ctx1, items, (L - 1) % 2, c + 0 * z1)
    check(int(P.beta('s').coeffs()[0]) == rl[s][0] and int(P.beta('j').coeffs()[0]) == rl[j][0], 'REGRESS: Path forms = domains.rule')
led.append(dict(id='WL-REGRESS', status='REGRESSION', what=f'{nreg} (path, j, s) cases: the lemma, the quotient bound of beta_main; Path forms against domains.rule'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_wlemma.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
