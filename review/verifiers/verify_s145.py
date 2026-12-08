"""v2.27: Propositions S145, S147 (a), (b) and S144 (the open start with a rise), independently of code/ (notes/S144_S147.md).

    python3 review/verifiers/verify_s145.py

ROWS     the rise letters: the two-variable middle generators from level 1 into level 2 (database): l = v R with v = (f, f y, K row,
         P row) an open prefix at tier j - 1 (f = 1; Lemma S146: y in the octagon O_{j-1}, a live K row c = +-1, D_1 >= A, |D_2|
         <= rho D_1, a live P row the mirror; K and P never both alive). Variables Z = 1 + z, X = Z + 1 + a, n_j = 1 + p,
         e = (Z + 1) tau / (2 (1 + tau)) in [0, (Z + 1)/2] (S146-E: n_j e <= Z/2), W = X_j + 2 Z_j + 2 + w (EXT-BOUND), both
         parities of j - 1; everything times 2 (1 + tau) (lib/rise.py).
S145     dead prefixes: every nonzero KU row has kt >= 1, |kp| <= sigma' kt, |pt| <= eps' kt at the 8 vertices of the octagon,
         sigma' = hatX'(W + 1)/D', eps' = hatX'/D', hatX' = (n_j + 1)(X + e) + n_j, D' = W + 1 - hatX' > 0; PU rows the mirror bounds.
S147A    live prefixes (K or P alive, c = +-1): the same bounds with kt >= 0 at every octagon vertex and cone vertex D = (A, +-rho A),
         and along the cone rays (affine forms: vertices and rays suffice); PU rows with pt.
S147B    the 57 KP rows: kp -+ kt >= 0 and kp -+ pt >= 0 on the same points and rays (kp >= ||lead||_inf).
B0       beta'_0 of the extended path at n' = 1 equals n_L (Pi + V) + 3 Pi - 1 (V: the part of Pi - 1 = sum_t n_t pr(t+1, L-1) over
         t of the parity of L - 1; V = X - Pi for L - 1 odd, Z for L - 1 even): one-step identities for Pi - 1 and X - Pi, and the
         rearrangement of the rule form, cross-checked against lib/domains.rule on 300 paths. W > beta'_0(n') - 1 >= beta'_0(1) - 1.
S144     every lead row (g_t, |g_p|, |g_k|) of the last generators (KU parts and mirrored PU parts, signs fixed in (c, W)): with
         x = z0 + 1 + a, z0 = o + a/2 + b (g = 3 z0 - x - 1 >= 0; o = 3 and the tighter e bound when j = L - 1 is odd >= 3),
         e <= (g^2/4 + g + z0)/(W - z0 + 1), the slices M = 1; M >= 2 with M - 1 - S >= 1; S = M - 1 (S143 (b)), both parities of
         j and of L - 1, W = lam B1 + (1 - lam) B2 + w with B1 = beta'_0(1) - 2, B2 = n_L (X_{L-1} + 2 Z_{L-1} + 1) + 1:
         D' >= hatX', g_t >= g_k (M - 1), D' (g_t - g_k (M - 1)) - hatX' (g_p + g_k M (W + 1)) >= 0 (nonnegative coefficients).
Writes review/out/ledger_s145.json.
"""
import json, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import flint
import sympy as sp
from exact import check
import core_d as K
import rise as RS
import lev2 as L2
import domains

t00 = time.time()
led = []
db = K.load_db()
gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
GM = set(gc['types']['mid']['generators'])
V = RS.V
rows = {'KU': set(), 'PU': set(), 'KP': set()}
nrise = 0
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        if any((x, y) in E for x in K.L1 for y in K.L2):
            nrise += 1
            M_ = sp.Matrix(9, 9, lambda i, j: sp.sympify(E.get((K.L1[i], K.L2[j]), 0)))
            l = (sp.Matrix([list(V)]) * M_).applyfunc(sp.expand)
            for i, lab in enumerate(('KU', 'PU', 'KP')):
                row = tuple(l[3 * i:3 * i + 3])
                if any(x != 0 for x in row):
                    rows[lab].add(row)
check(nrise == 144 and len(rows['KP']) == 57, f'ROWS: 144 rise generators, 57 KP rows ({nrise}, {len(rows["KP"])})')
DEADSUB = {V[i]: 0 for i in range(3, 9)}


def points(S, C, dead_ok):
    """(kind, (kt, pt, kp)) at octagon vertices x {dead, K-live c = +-1 at the cone vertices, P-live}, and along the cone rays"""
    two, Ah, Rn = S['two'], S['Ah'], S['Rn']
    z0 = 0 * RS.one

    def val(y, cv, Dp, Pp):
        return [c_[V[0]] * two + c_[V[1]] * y[0] + c_[V[2]] * y[1] + c_[V[3]] * cv * two + c_[V[4]] * Dp[0] + c_[V[5]] * Dp[1]
                + c_[V[6]] * Pp[0] + c_[V[7]] * Pp[1] + c_[V[8]] * Pp[2] for c_ in C]
    out = []
    for y in S['verts']:
        if dead_ok:
            out.append(('dead', val(y, 0, (z0, z0), (z0, z0, z0))))
        for cv in (1, -1):
            for s in (1, -1):
                out.append(('K', val(y, cv, (Ah, s * Rn), (z0, z0, z0))))
                out.append(('P', val(y, 0, (z0, z0), (cv * two, s * Rn, Ah))))
    for s in (1, -1):
        out.append(('ray', [c_[V[4]] * Ah + c_[V[5]] * s * Rn for c_ in C]))
        out.append(('ray', [c_[V[7]] * s * Rn + c_[V[8]] * Ah for c_ in C]))
    return out


cnt = {'S145': 0, 'S147A': 0, 'S147B': 0}
for par in (0, 1):
    S = RS.setup(par)
    two, Xh, Dh, Wv = S['two'], S['Xh'], S['Dh'], S['W']
    check(RS.nonneg(Dh - 1) and RS.nonneg(S['Ah'] - 1), 'ROWS: D\' > 0 and A > 0')
    for lab in ('KU', 'PU'):
        for row in rows[lab]:
            C = [{s_: RS.tofl(cc, S) for s_, cc in RS.linear(x).items()} for x in row]
            deadnz = any(sp.expand(x.subs(DEADSUB)) != 0 for x in row)
            for kind, (kt, pt_, kp) in points(S, C, deadnz):
                lead, oth = (kt, pt_) if lab == 'KU' else (pt_, kt)
                conds = [Xh * (Wv + 1) * lead - Dh * kp, Xh * (Wv + 1) * lead + Dh * kp, Xh * lead - Dh * oth, Xh * lead + Dh * oth,
                         lead - (two if kind == 'dead' else 0)]
                check(all(RS.nonneg(x) for x in conds), f'{"S145" if kind == "dead" else "S147A"}: {lab} row {row} ({kind}, parity {par})')
                cnt['S145' if kind == 'dead' else 'S147A'] += 1
    for row in rows['KP']:
        C = [{s_: RS.tofl(cc, S) for s_, cc in RS.linear(x).items()} for x in row]
        for kind, (kt, pt_, kp) in points(S, C, True):
            check(all(RS.nonneg(x) for x in (kp - kt, kp + kt, kp - pt_, kp + pt_)), f'S147B: KP row {row} ({kind}, parity {par})')
            cnt['S147B'] += 1
led.append(dict(id='S145-DEAD', status='ANALYTIC_PROOF', what=f'Proposition S145: dead post-rise KU/PU rows, kt >= 1 and the sigma\', eps\' bounds ({cnt["S145"]} point checks, both parities)'))
led.append(dict(id='S147-LIVE', status='ANALYTIC_PROOF', what=f'Proposition S147 (a): live post-rise KU/PU rows ({cnt["S147A"]} point and ray checks)'))
led.append(dict(id='S147-KP', status='ANALYTIC_PROOF', what=f'Proposition S147 (b): 57 KP rows have kp >= ||lead||_inf ({cnt["S147B"]} checks)'))
print(f'S145, S147 ({time.time() - t00:.0f}s)', flush=True)

# ---------------------------------------------------------------- B0
nt, Pv, Uv = sp.symbols('nt Pv Uv')
for odd in (True, False):        # Pi - 1 and U = X - Pi: Pi' - 1 = (n + 1)(Pi - 1) + n; U' = (n + 1) U + n [t odd]
    X_, Z_ = Pv + Uv, Pv - 1 - Uv
    Xn = (nt + 1) * X_ + (nt if odd else 0); Pn = (nt + 1) * Pv; Un = (nt + 1) * Uv + (nt if odd else 0)
    check(sp.expand(Xn - (Pn + Un)) == 0 and sp.expand((nt + 1) * Z_ + (0 if odd else nt) - (Pn - 1 - Un)) == 0, 'B0: X = Pi + U, Z = Pi - 1 - U (step)')
rnd = random.Random(11)
for _ in range(300):
    ns = [rnd.randint(1, 6) for _ in range(rnd.randint(3, 9))]
    L = len(ns) - 1
    X, Z = ns[0] + 1, ns[0]
    for t in range(1, L):
        n_ = ns[t]
        X, Z = (n_ + 1) * X + (n_ if t % 2 else 0), (n_ + 1) * Z + (0 if t % 2 else n_)
    Pi = domains.pr(ns, 0, L - 1)
    Vv = X - Pi if (L - 1) % 2 else Z
    b0, _ = domains.rule([1] + ns)[0]
    check(b0 == ns[L] * (Pi + Vv) + 3 * Pi - 1, 'B0: beta\'_0(1) = n_L (Pi + V) + 3 Pi - 1 (lib/domains.rule)')
led.append(dict(id='S144-B0', status='ANALYTIC_PROOF', what="beta'_0 of the extended path at n' = 1: n_L (Pi + V) + 3 Pi - 1, V = X - Pi (L - 1 odd) or Z (L - 1 even); nondecreasing in n'"))

# ---------------------------------------------------------------- S144
CO = L2.lastcols(db, gc)
cs = sp.Symbol('c', positive=True)
import uparts as U
lead = set()
for g, col in CO.items():
    for (gt, gp, gk) in ((col[0], col[1], col[2]), (col[4], col[3], col[5])):
        if any(sp.expand(x) != 0 for x in (gt, gp, gk)):
            lead.add(tuple(sp.expand(x.subs(U.c, cs)) for x in (gt, gp, gk)))
ctx = flint.fmpq_mpoly_ctx.get(('a', 'b', 'p', 'q', 's', 'r', 'w'), 'lex')
a, b, p, q, s, r, w = ctx.gens()
one = ctx.from_dict({(0,) * 7: 1})
nonneg = lambda P: all(c_ >= 0 for c_ in P.coeffs())


def tofl(e, cv, Wv):
    P = sp.Poly(sp.expand(e), cs, K.W)
    out = 0 * one
    for (i, j), co in P.terms():
        out = out + flint.fmpq(int(sp.numer(co)), int(sp.denom(co))) * cv ** i * Wv ** j
    return out


LAMS = [sp.Rational(3, 4), sp.Rational(1, 2), 1, 0, sp.Rational(1, 4), sp.Rational(7, 8), sp.Rational(15, 16)]
ncase = 0
lamuse = {}
for jodd in (True, False):
    for Lodd in (True, False):
        for slice_ in ('M=1', 'M>=2', 'S=M-1'):
            if slice_ == 'M=1' and Lodd != jodd:
                continue
            tight = jodd and slice_ == 'M=1'
            z0 = (3 if tight else 1) + a / 2 + b + 0 * one
            x = z0 + 1 + a
            g = 3 * z0 - x - 1
            n = 1 + p
            c = 1 + q
            if slice_ == 'M=1':
                M, Sv = one, 0 * one
            elif slice_ == 'M>=2':
                M, Sv = s + r + 2, s
            else:
                M, Sv = 2 + s, 1 + s
            Xj = (n + 1) * x + (n if jodd else 0)
            Zj = (n + 1) * z0 + (0 if jodd else n)
            XL, ZL = Xj * M + Sv, Zj * M + (M - 1 - Sv)
            PiL = (XL + ZL + 1) / 2
            B1 = c * (PiL + ((XL - PiL) if Lodd else ZL)) + 3 * PiL - 1 - 2
            B2 = c * (XL + 2 * ZL + 1) + 1
            for row in sorted(lead, key=str):
                found = None
                for lam in LAMS:
                    lf = flint.fmpq(int(sp.numer(lam)), int(sp.denom(lam)))
                    Wv = lf * B1 + (1 - lf) * B2 + w
                    gt = tofl(row[0], c, Wv)
                    gp0, gk0 = tofl(row[1], c, Wv), tofl(row[2], c, Wv)
                    gp = gp0 if nonneg(gp0) else (-gp0 if nonneg(-gp0) else None)
                    gk = gk0 if nonneg(gk0) else (-gk0 if nonneg(-gk0) else None)
                    check(gp is not None and gk is not None, f'S144: sign of g_p, g_k fixed for {row}')
                    den = Wv - z0 + 1
                    num = (b * b / 4 + 2 * b + z0) if tight else ((g / 2) ** 2 + g + z0)
                    Xh = (n + 1) * (x * den + num) + n * den
                    Dh = (Wv + 1) * den - Xh
                    conds = [den - 1, Dh - Xh, gt - gk * (M - 1), Dh * (gt - gk * (M - 1)) - Xh * (gp + gk * M * (Wv + 1))]
                    if all(nonneg(cc) for cc in conds):
                        found = lam
                        break
                check(found is not None, f'S144: no lambda for {row} (j odd {jodd}, L - 1 odd {Lodd}, {slice_})')
                lamuse[str(found)] = lamuse.get(str(found), 0) + 1
                ncase += 1
check(len(lead) == 29 and ncase == 290, f'S144: 29 lead rows x 10 slices ({len(lead)}, {ncase})')
# the parametrization: g = 3 z0 - x - 1 = 2 (o - 1) + 2 b >= 0 (S143 (a)); e bound from S143 (c), S146 (c) (see notes)
gs, us, prs, bs = sp.symbols('gs us prs bs', nonnegative=True)
check(sp.expand((1 + prs) * (1 + us) ** 2 - ((1 + prs) + 2 * us * (1 + prs) + us ** 2 * (1 + prs))) == 0, 'S144: pr n_0^2 = pr + 2 u pr + u^2 pr')
led.append(dict(id='S144-FINAL', status='ANALYTIC_PROOF', what=f'Proposition S144: 29 lead rows x (parities of j, L - 1, three M-slices) = {ncase} cases with nonnegative coefficients ({lamuse})'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_s145.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
