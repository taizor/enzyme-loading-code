"""v2.17: kinds (b) and (c) of Proposition S131 for every length (rows C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre,
C157_charts), independently of code/ (notes/KIND_BC.md, lib/kindbc.py).

    python3 review/verifiers/verify_kindbc.py [--resume]

COLUMNS   kind (b): the 17 last columns without KP part (22 (column, block) parts); kind (c): the 16 with KP part (10 parts).
COVER     every (path, j, f), 1 <= j <= L - 3, j < f <= L - 1, of every length lies in one of the 20 configurations
          (shape classes: parities, f - j, S2 length, e2 split for T even); J1 = S0 = S1 = 0.
KIND-B    every part, every configuration: nonnegative coefficients on a rule-form domain (shrink (D(X_{f-1} - 1) - 1) Q3).
KIND-C    the six parts other than 247 U, 181 K, 255 U, 175 K on a rule-form domain (shrink D(X_{f-1} - 1) Q3, any n_f).
VALUE-C   the four tight parts: model value = W1^2 V_c (+ c W1^2 + c rho W1^2 for 255, 175), V_c = W1 - c rho -
          (c + 1)(D Z_c + 2 (P - 1) rho), Z_c = Z' - (k - 1)(X_{f-1} - 1) Q3 (k = 1 for n_f = 1, 2 for n_f >= 2), Delta = 0;
          V_c W1 = G(W1 - R_c) (the identity of verify_nonexit.py with Delta = 0).
CHARTS-C  the layouts of lib/d1g (eps = 1) with case H split by n_f = 1 | 2 <= n_f <= n_h = an independent list; R_c and
          e3 = 0 per layout against the Path quantities; every layout closed (MONO and G2 with M >= Y, or M > 0 and H, at a
          form or a mixture) after a branch-and-bound on integer parameters; leaves re-checked with the formulas of this file
          (Delta = 0 written here), complete branch trees. Checkpoints review/out/kindbc_ckpt_<mode>.jsonl (--resume).
REGRESS   explicit paths: G_c >= 0 and MONO at max(beta_h, beta_f, beta_last).
Writes review/out/ledger_kindbc.json.
"""
import itertools, json, os, random, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check

t00 = time.time()
led = []
OUT = os.path.join(R_, 'out')
os.makedirs(OUT, exist_ok=True)
RESUME = '--resume' in sys.argv
TIGHT = {'last-247': ('U', 0), 'last-181': ('K', 0), 'last-255': ('U', 1), 'last-175': ('K', 1)}
DOMS = ('beta_s', 'blast', 'bmain', 'beta_j', 'beta_j1', 'beta_0')

import exitd as X
import kindbc as KB
import d1g


def nonneg(p):
    return p.is_zero() or min(int(x) for x in p.coeffs()) >= 0


def run_cf(cf):
    """KIND-B, KIND-C six parts, VALUE-C for one configuration"""
    q = X.quantities(cf)
    doms = X.all_domains(cf, q)
    c = q['c']
    used = {}
    for kind in ('b', 'c'):
        for ci, cv in KB.columns(kind):
            for blk in ('U', 'K'):
                ix = (0, 1, 2) if blk == 'U' else (4, 3, 5)
                if all(cv[i] == 0 for i in ix):
                    continue
                info = KB.sides(cv, blk)
                if kind == 'c' and ci in TIGHT:
                    if TIGHT[ci][0] != blk:
                        return X.label(cf), f'COLUMNS: tight part {ci} in block {blk}', None
                    W1 = doms['beta_s'] + X.G['w']
                    for k in (1, 2):
                        p, aux = KB.part_value(cf, q, W1, cv, blk, 'c', k=k, info=info)
                        Zc = q['XL'] - q['Q2'] * (q['Xsm1'] - 1) - (0 if cf['lodd'] else 1) - (k - 1) * (q['Xsm1'] - 1) * q['Q2']
                        V = W1 ** 3 - c * aux['rW'] - (c + 1) * (aux['DW'] * W1 * Zc + 2 * (q['P'] - 1) * aux['rW'])
                        big = TIGHT[ci][1]
                        if not (p - V - (c * W1 * W1 + c * aux['rW'] if big else 0)).is_zero():
                            return X.label(cf), f'VALUE-C {ci} k={k}', None
                    continue
                hit = None
                for dn in DOMS:
                    if dn in doms:
                        p, _ = KB.part_value(cf, q, doms[dn] + X.G['w'], cv, blk, kind, k=1, info=info)
                        if X.nonneg(p):
                            hit = dn
                            break
                if hit is None:
                    return X.label(cf), f'KIND-{kind.upper()} {ci}:{blk}', None
                used[f'{kind}:{ci}:{blk}'] = hit
    return X.label(cf), None, used


# ---------------------------------------------------------------- kind (c) charts: verifier-side tests
def vpolys(A, tau, lam=None, want=('MONO', 'MY', 'G2', 'H', 'M')):
    """Delta = 0 (kind (c)); tt^2 MONO, M - Y, tt^3 G2, tt^4 H"""
    if lam is None:
        Mt, Sc = A['M'], 1 + 0 * tau
    else:
        Mt, Sc = lam[2] * lam[0] + lam[3] * lam[1], lam[2] + lam[3]
    Yt, Rt, Xt, Pt, ct = (A[k] * Sc for k in ('Y', 'R', 'Xj', 'Pj', 'c'))
    tt = tau * Sc
    Kt = 2 * (ct + tt) * (Pt - tt) + ct * tt
    wt = Mt - Rt
    out = {}
    if 'M' in want:
        out['M'] = Mt
    if 'MONO' in want:
        out['MONO'] = tt * (2 * Mt - Rt + Yt)
    if 'MY' in want:
        out['MY'] = Mt - Yt
    if 'G2' in want:
        out['G2'] = tt * Yt * Yt + tt * Yt * wt + tt * Mt * wt - 2 * Kt * Xt
    if 'H' in want:
        out['H'] = tt * Mt * (Yt * Yt + Yt * wt + Mt * wt) - Kt * Xt * (Mt + Yt)
    return out


def vtests(A, tau, kind, lam=None):
    if kind not in ('G2', 'H'):
        return False
    q = vpolys(A, tau, lam, want=('MONO', 'MY', 'G2') if kind == 'G2' else ('MONO', 'H', 'M'))
    if not nonneg(q['MONO']):
        return False
    if kind == 'G2':
        return nonneg(q['MY']) and nonneg(q['G2'])
    z = q['M'].compose(*([0 * q['M']] * q['M'].context().nvars()))
    return nonneg(q['M']) and not z.is_zero() and int(z.coeffs()[0]) > 0 and nonneg(q['H'])


def positive_const(p):
    if p.is_zero() or not nonneg(p):
        return False
    z = p.compose(*([0 * p] * p.context().nvars()))
    return (not z.is_zero()) and int(z.coeffs()[0]) > 0


def recheck(L, leaves):
    P, groups, tau, raws, jn = KB.build_c(L)
    base = {k: {a: d1g.homog_atom(v, groups) for a, v in A.items()} for k, A in raws.items()}
    paths = []
    for path, how in leaves:
        As, tt = base, tau
        steps = [] if path == '-' else path.split('/')
        for st in steps:
            var, op = (st[:-2], '=0') if st.endswith('=0') else (st[:-3], '>=1')
            if var not in ('B', 'C', 'SS', 'TS', 'SM', 'TM'):
                return f'branch on a non-integer parameter {var}'
            As, tt = d1g.subst(As, tt, var, None if op == '=0' else 1)
        kind, rest = how.split(':')
        if '+' not in rest:
            ok = vtests(As[rest], tt, kind)
        elif rest.endswith(' slopes'):
            a_, b_ = rest[:-7].split('+')
            fa, fb = As[a_]['M'] - As[a_]['R'], As[b_]['M'] - As[b_]['R']
            Ka, Kb = fa.derivative('C'), fb.derivative('C')
            ok = nonneg(-Ka) and nonneg(Kb) and positive_const(Kb - Ka) and \
                vtests(As[a_], tt, kind, lam=(As[a_]['M'], As[b_]['M'], Kb, -Ka))
        else:
            pa, pb = rest.split('+')
            a_, la, b_, lb = pa[0], int(pa[1:]), pb[0], int(pb[1:])
            ok = la > 0 and lb > 0 and vtests(As[a_], tt, kind, lam=(As[a_]['M'], As[b_]['M'], la + 0 * tt, lb + 0 * tt))
        if not ok:
            return f'leaf {path} {how}'
        paths.append(steps)

    def complete(ps):
        if [] in ps:
            return len(ps) == 1
        var = ps[0][0][:-2] if ps[0][0].endswith('=0') else ps[0][0][:-3]
        z = [p[1:] for p in ps if p[0] == var + '=0']
        o = [p[1:] for p in ps if p[0] == var + '>=1']
        return len(z) + len(o) == len(ps) and z and o and complete(z) and complete(o)
    return None if complete(paths) else 'branch tree incomplete'


def run_layout(L):
    t = time.time()
    P, groups, tau, raws, jn = KB.build_c(L)
    for k, A in raws.items():
        for a, v in A.items():
            if not d1g.group_affine(v, groups):
                return KB.label_c(L), f'AFFINE {k}:{a}', [], 0
    ok, leaves = KB.certify_c(L)
    if not ok:
        return KB.label_c(L), 'REGION', leaves, 0
    return KB.label_c(L), recheck(L, leaves), leaves, round(time.time() - t, 1)


def regions(mode, Pool):
    ck = os.path.join(OUT, f'kindbc_ckpt_{mode}.jsonl')
    done = {}
    if RESUME and os.path.exists(ck):
        for line in open(ck):
            r = json.loads(line)
            done[r['label']] = r
    elif os.path.exists(ck):
        os.remove(ck)
    Ls = [L for reg in ('A', 'B', 'C') for L in KB.layouts_c(mode, reg)]
    labs = [KB.label_c(L) for L in Ls]
    check(len(set(labs)) == len(labs), f'CHARTS-C: unique labels {mode}')
    todo = [L for L in Ls if KB.label_c(L) not in done]
    with Pool(2, maxtasksperchild=10) as pool, open(ck, 'a') as fh:
        for lab, err, leaves, sec in pool.imap_unordered(run_layout, todo, chunksize=1):
            check(err is None, f'CHARTS-C: {err} {lab}')
            r = dict(label=lab, leaves=leaves, sec=sec)
            fh.write(json.dumps(r) + '\n')
            fh.flush()
            done[lab] = r
    nl = sum(len(done[l]['leaves']) for l in labs)
    check(all(done[l]['leaves'] for l in labs), f'CHARTS-C: leaves {mode}')
    print(f'CHARTS-C {mode}: {len(labs)} layouts, {nl} leaves ({time.time() - t00:.0f}s)', flush=True)
    return len(labs), nl


if __name__ == '__main__':
    import multiprocessing
    Pool = multiprocessing.get_context('fork').Pool
    SpawnPool = multiprocessing.get_context('spawn').Pool

    # ------------------------------------------------------------ COLUMNS
    cb, cc = KB.columns('b'), KB.columns('c')
    nb = sum(1 for _, cv in cb for blk in ('U', 'K') if not all(cv[i] == 0 for i in ((0, 1, 2) if blk == 'U' else (4, 3, 5))))
    nc = sum(1 for _, cv in cc for blk in ('U', 'K') if not all(cv[i] == 0 for i in ((0, 1, 2) if blk == 'U' else (4, 3, 5))))
    check(len(cb) == 17 and nb == 22 and len(cc) == 16 and nc == 10 and len(cb) + len(cc) == 33, f'COLUMNS: {len(cb)} {nb} {len(cc)} {nc}')
    check(all(ci in dict(cc) for ci in TIGHT), 'COLUMNS: the tight parts have a KP part')
    led.append(dict(id='BC-COLUMNS', status='ANALYTIC_PROOF', what='kind (b): 17 last columns without KP part, 22 parts; kind (c): 16 with KP part, 10 parts'))
    print(f'COLUMNS ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ COVER (f in the role of s)
    cfs = KB.exit_configs_f()
    hit, ncls = set(), 0
    for jo, so, lo, gap, s2len, e2c in itertools.product((0, 1), (0, 1), (0, 1), ('1', '2+'), (0, 1, 2), ('le', 'eq')):
        if gap == '1' and so == jo or s2len == 0 and (gap == '1' or lo != so) or s2len == 1 and lo == so:
            continue
        if e2c == 'eq' and (lo or s2len == 0):
            continue
        want = dict(PARAM='I' if gap == '1' else 'II', jodd=jo, sodd=so, lodd=lo)
        if gap == '1':
            want['s2'] = 'one' if s2len == 1 else 'multi'
        elif not lo:
            want['s2'] = 'empty' if s2len == 0 else ('ne1' if e2c == 'eq' else 'ne0')
        m_ = [k for k, cf in enumerate(cfs) if all(cf.get(a) == b for a, b in want.items()) and 'bmin' not in cf]
        check(len(m_) >= 1, f'COVER: no configuration for {want} gap {gap} S2 length {s2len}')
        hit.update(m_)
        ncls += 1
    check(hit == set(range(len(cfs))) and len(cfs) == 20, 'COVER: every configuration is used')
    led.append(dict(id='BC-COVER', status='ANALYTIC_PROOF', what=f'{ncls} shape classes of (path, j, f) of every length in the 20 configurations (n_f >= 1 free)'))
    print(f'COVER: {ncls} shape classes ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ CHARTS-C coverage, R_c, e3 = 0
    ncov = 0
    for mode in ('m1', 'm2', 'm3'):
        for reg in ('A', 'B', 'C'):
            exp = set()
            for L in d1g.layouts(mode, reg):
                if L['eps'] == 1:
                    nfs = (('one',) if mode == 'm1' else ('one', 'two')) if L['case'] == 'H' else ('two',)
                    exp |= {d1g.label(L) + ' nf=' + nf for nf in nfs}
            got = [KB.label_c(L) for L in KB.layouts_c(mode, reg)]
            check(len(got) == len(set(got)) and set(got) == exp, f'CHARTS-C: layouts {mode} {reg}')
            for L in KB.layouts_c(mode, reg):
                P, groups, tau, raws, jn = KB.build_c(L)
                P0, groups0, tau0, forms0, jn0, eps0 = d1g.build(L)
                m = {'m1': 1 + 0 * d1g.one, 'm2': 2 + 0 * d1g.one, 'm3': 3 + d1g.g['M']}[mode]
                gens = list(d1g.ctx.gens())
                if L['case'] == 'H' and L['nf'] == 'one':
                    gens[d1g.IX['b']] = 1 + 0 * d1g.one
                sub = lambda e: e.compose(*gens)
                Rc = sub(P0.R(j=jn0, s='s') - (0 if L['nf'] == 'one' else (P0.c + 1) * (P0.t['s']['Xm1'] - 1) * P0.after('s')))
                gr = {str(u): nums for _, nums, u in groups}
                for k in raws:
                    check(raws[k]['R'] == Rc and raws[k]['e3'].is_zero(), f'CHARTS-C: R_c and e3 = 0 {KB.label_c(L)}')
                if L['case'] == 'H':
                    check(('ub' not in gr) if L['nf'] == 'one' else gr['ub'] == (2 + d1g.g['ub'] * m,), f'CHARTS-C: n_f range {KB.label_c(L)}')
                ncov += 1
    led.append(dict(id='BC-CHARTS', status='ANALYTIC_PROOF', what=f'{ncov} kind (c) layouts = the d1g layouts split by n_f = 1 | n_f >= 2 '
                    '(case H); R_c = R - [n_f >= 2](c + 1)(X_{f-1} - 1) Q3 and Delta = 0 per layout'))
    print(f'CHARTS-C coverage: {ncov} layouts ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ REGRESS (explicit paths)
    import domains
    rnd = random.Random(1717)
    nreg = 0
    minrel = None
    for trial in range(1500):
        T_ = rnd.randint(5, 10)
        ns = [rnd.choice([1, 1, 1, 2, 2, 3, 5]) for _ in range(T_)]
        L_ = T_ - 1
        c = ns[L_]
        rl = domains.rule(ns)
        Xc = [ns[0] + 1]
        for t in range(1, L_):
            Xc.append((ns[t] + 1) * Xc[-1] + (ns[t] if t % 2 else 0))
        PiL = domains.pr(ns, 0, L_ - 1)
        E0 = sum(ns[k] * domains.pr(ns, k + 1, L_ - 2) for k in range(0, L_ - 1) if k % 2 == 0)
        bl = 2 * PiL + (c - 1) * Xc[L_ - 1] - 1 if (L_ - 1) % 2 else c * Xc[L_ - 1] + E0 + c
        for j in range(1, L_ - 2):
            h = max(range(j + 1), key=lambda i: (ns[i], -i))
            for f in range(j + 1, L_):
                Q3 = domains.pr(ns, f + 1, L_ - 1)
                kk = 1 if ns[f] == 1 else 2
                Zc = Xc[L_ - 1] - Q3 * (Xc[f - 1] - 1) - (0 if (L_ - 1) % 2 else 1) - (kk - 1) * (Xc[f - 1] - 1) * Q3
                Y = 2 * (ns[j] + 1) * Xc[j - 1]
                R = (c + 1) * Zc + Y
                Pj = domains.pr(ns, j + 1, L_ - 1)
                K = 2 * (c + 1) * (Pj - 1) + c
                W1 = Fraction(max(rl[h][0], rl[f][0], bl))
                Gv = Y * Y + Y * (W1 - R) + W1 * (W1 - R) - K * Xc[j] * (1 + Y / W1)
                check(Gv >= 0 and 2 * W1 - R + Y >= 0, f'REGRESS: G_c >= 0 {ns} {j} {f}')
                rel = Gv / (W1 * W1)
                minrel = rel if minrel is None else min(minrel, rel)
                nreg += 1
    led.append(dict(id='BC-REGRESS', status='REGRESSION', what=f'{nreg} explicit (path, j, f) cases: G_c >= 0 at max(beta_h, beta_f, beta_last) '
                    f'(smallest G_c / W1^2 = {float(minrel):.4f})'))
    print(f'REGRESS: {nreg} ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ KIND-B, KIND-C six parts, VALUE-C
    nb_t, used_all = 0, {}
    with Pool(2) as pool:
        for lab, err, used in pool.imap_unordered(run_cf, cfs):
            check(err is None, f'{err} {lab}')
            for k, v in used.items():
                used_all[v] = used_all.get(v, 0) + 1
            nb_t += len(used)
    led.append(dict(id='BC-KINDB', status='ANALYTIC_PROOF', what='kind (b): 22 parts x 20 configurations on rule-form domains (shrink of Lemma S128 at the last non-carrier)'))
    led.append(dict(id='BC-SIXC', status='ANALYTIC_PROOF', what='kind (c): the six parts other than the tight four, 20 configurations, on rule-form domains'))
    led.append(dict(id='BC-VALUEC', status='ANALYTIC_PROOF', what='kind (c): model value of the four tight parts = W1^2 V_c, k = 1, 2, 20 configurations'))
    print(f'KIND-B, KIND-C, VALUE-C: {nb_t} domain tests {used_all} ({time.time() - t00:.0f}s)', flush=True)

    # ------------------------------------------------------------ CHARTS-C regions
    tot, nl = 0, 0
    for mode, P_ in (('m1', Pool), ('m2', Pool), ('m3', SpawnPool)):
        a, b = regions(mode, P_)
        tot += a; nl += b
    led.append(dict(id='BC-REGIONS', status='ANALYTIC_PROOF', what=f'kind (c) tight parts: {tot} layouts, {nl} leaves, MONO and G2 or H with '
                    'Delta = 0, re-checked with the formulas of this file; branching on integer parameters only'))
    json.dump(led, open(os.path.join(OUT, 'ledger_kindbc.json'), 'w'), indent=1)
    print(f'VERIFIED ({time.time() - t00:.0f}s)')
