"""v2.12: the (C1) search (generator) and its independent verification for the rows of Proposition S124, sharing one
code path. A row is a ROWS entry: the tails, the expected numbers of U parts and mirror representatives, the parity
classes that occur, the cascade of regions and the region class. The mirror of Lemma S72 is used once: one U part of
each mirror pair, at both similarities, which are exchanged by V1 <-> V2 (checked in SETUP).

    generate(row, argv)   search the cascade for every representative case; writes certificates/<cert>
    verify(row, argv)     SETUP checks, then the certified region of every case (Bj unless listed); writes the ledger
"""
import hashlib, json, os, sys, time
from multiprocessing import Pool
import core_d as K
import c1
import c1t
import core_t
import short
from exact import check

ROWS = {
    'P146a': dict(cert='core_a1.json', ledger='ledger_core_a1.json', n_u=19920, n_reps=9960,
                  classes=[('odd', 'even'), ('even', 'odd')], cascade=['Bj', 'BL1x'],
                  what='Proposition S124 (a): top-tier kind (d), j = L - 4, two-tier S1 (RegionTop, lower = 2)'),
    'P146b_top': dict(cert='core_bt1.json', ledger='ledger_core_bt1.json', n_u=19920, n_reps=9960,
                      classes=short.CLASSES_B, cascade=short.CASCADE_B, family='top',
                      what='Proposition S124 (b), tier L - 1: one-tier S1, exact similarities, theta_{L-1} exact'),
    'P146b_j1': dict(cert='core_bj1.json', ledger='ledger_core_bj1.json', n_u=19752, n_reps=9876,
                     classes=short.CLASSES_B, cascade=short.CASCADE_B, family='j1',
                     what='Proposition S124 (b), tier j + 1: twelve letters, one-tier word, theta_{j+1} exact, rho >= W - n_{L-1} + 1'),
}


def region(row, nm, cls):
    jo, to = cls[0] == 'odd', cls[1] == 'odd'
    if row == 'P146a':
        return c1t.RegionTop(nm, jo, to, lower=2)
    return short.RegionShort(nm, jo, to, ROWS[row]['family'])


def build(row, R_):
    db = K.load_db()
    gc = json.load(open(os.path.join(R_, 'certificates', 'generator_cones.json')))
    mid, last = gc['types']['mid']['generators'], gc['types']['last']['generators']
    if row == 'P146b_j1':
        S, R, Cl, Gs, tl = short.tails_j12(db, mid, last)
    else:
        S, R, Cl, Gs, tl = core_t.tails_t(db, mid, last)
    Ul = c1.u_parts(tl)
    digest = hashlib.sha256('\n'.join('|'.join(str(x) for x in u) for u in Ul).encode()).hexdigest()
    reps, partner = c1.representatives(Ul)
    return Ul, digest, reps, partner


_U = None
_R = {}
_ROW = None


def _init(ser, row):
    global _U, _ROW
    C = K.ctx9()
    _U = [tuple(C.from_dict({tuple(k): v for k, v in x}) for x in u) for u in ser]
    _ROW = row


def _reg(cls, nm):
    key = (cls, nm)
    if key not in _R:
        _R[key] = region(_ROW, nm, cls)
    return _R[key]


def _search(job):
    cls, idx = job
    out = {}
    for i in idx:
        for s in (0, 1):
            res = None
            for nm in ROWS[_ROW]['cascade']:
                if _reg(cls, nm).case(_U[i], s):
                    res = nm
                    break
            out[f'{i}:{s}'] = res
    return cls, out


def _check(job):
    cls, items = job
    return [(i, s, nm) for i, s, nm in items if not _reg(cls, nm).case(_U[i], s)]


def bind_region(row, Rg, c):
    """identity of the region with the statement (v2.12): the lower word, its exact similarities and the box values"""
    if row == 'P146a':
        check(Rg.lower == 2, f'{c}: S1 of exactly two tiers (lower = 2)')
        return
    gens = Rg.ctx.gens()
    av, n1, nm, cv = 1 + gens[0], 1 + gens[1], 1 + gens[2], 1 + gens[3]
    letter, word = (nm, n1) if ROWS[row]['family'] == 'top' else (n1, nm)
    want = {(str(-(word + 1)), str(-word), '0'), (str(-(word + 1)), '0', str(-word))}
    got = {tuple(str(x) for x in s_) for s_ in Rg.sims}
    check(got == want, f'{c}: the two exact one-tier similarities of the word (Lemma S108, k = 1)')
    check(str(Rg.subs[3]) == str(letter) and str(Rg.subs[1]) == str(cv), f'{c}: the letter size and n_L')
    Wd = Rg.Wd
    if ROWS[row]['family'] == 'top':
        check(Rg.rho is None and (Rg.hn - (cv + 1)).is_zero() and (Rg.hd - (Wd - cv + 1)).is_zero(),
              f'{c}: theta_{{L-1}} = (n_L + 1)/(W - n_L + 1), no rho (Lemma S99)')
    else:
        check((Rg.hn * (Wd - cv + 1) * (Wd - word + 1) - Rg.hd * ((cv + 1) + word * (Wd - cv + 1))).is_zero()
              and (Rg.hd - (Wd - cv + 1) * (Wd - word + 1)).is_zero(),
              f'{c}: theta_{{j+1}} = (theta_{{L-1}} + n_{{L-1}})/(W - n_{{L-1}} + 1) (Lemma S99 recursion)')
        check((Rg.rho - (Wd - word + 1)).is_zero(), f'{c}: rho_bar = W - n_{{L-1}} + 1 (Lemma S99)')


def _ser(Ul):
    return [tuple(tuple((tuple(k), v) for k, v in x.to_dict().items()) for x in u) for u in Ul]


def _arg(argv, k, default=None, conv=str):
    return conv(argv[argv.index(k) + 1]) if k in argv else default


def generate(row, R_, argv):
    spec = ROWS[row]
    workers = _arg(argv, '--workers', 2, int)
    t0 = time.time()
    Ul, digest, reps, partner = build(row, R_)
    print(f'{row}: {len(Ul)} U parts, {len(reps)} mirror representatives, digest {digest[:16]} ({time.time() - t0:.0f}s)', flush=True)
    part = os.path.join(R_, 'out', spec['cert'].replace('.json', '_partial.json'))
    os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
    done = json.load(open(part)) if os.path.exists(part) else {}
    if done.get('digest') != digest:
        done = dict(digest=digest, res={})
    B = 60
    jobs = [(cls, reps[i:i + B]) for cls in spec['classes'] for i in range(0, len(reps), B)
            if f'{cls[0]}{cls[1]}:{reps[i]}:0' not in done['res']]
    with Pool(workers, initializer=_init, initargs=(_ser(Ul), row)) as pool:
        for k_, (cls, out) in enumerate(pool.imap_unordered(_search, jobs)):
            done['res'].update({f'{cls[0]}{cls[1]}:{kk}': v for kk, v in out.items()})
            json.dump(done, open(part, 'w'))
            if k_ % 20 == 0:
                print(f'{len(done["res"])} / {2 * len(spec["classes"]) * len(reps)} cases ({time.time() - t0:.0f}s)', flush=True)
    cert = dict(version='v2.12', row=row, u_digest=digest, u_parts=len(Ul), representatives=reps, cascade=spec['cascade'], classes={})
    for cls in spec['classes']:
        c = f'{cls[0]}{cls[1]}'
        res = {k.split(':', 1)[1]: v for k, v in done['res'].items() if k.startswith(c + ':')}
        assert len(res) == 2 * len(reps)
        cert['classes'][c] = dict(region={k: v for k, v in res.items() if v != 'Bj'}, failures=sorted(k for k, v in res.items() if v is None),
                                  counts={nm: sum(1 for v in res.values() if v == nm) for nm in spec['cascade'] + [None]})
        print(c, cert['classes'][c]['counts'], flush=True)
    json.dump(cert, open(os.path.join(R_, 'certificates', spec['cert']), 'w'), indent=1)
    print(f'done ({time.time() - t0:.0f}s)')


def verify(row, R_, argv):
    spec = ROWS[row]
    workers = _arg(argv, '--workers', 2, int)
    only = _arg(argv, '--only', None, lambda s: s.split(','))
    rr = _arg(argv, '--reps', None, lambda s: tuple(map(int, s.split(':'))))
    if rr and only is None:
        sys.exit('--reps needs --only')
    run = lambda s: only is None or s in only
    t00 = time.time()
    cert = json.load(open(os.path.join(R_, 'certificates', spec['cert'])))
    Ul, digest, reps, partner = build(row, R_)
    led = []
    allcls = {a + b for a, b in c1.CLASSES}
    if run('SETUP'):
        check(len(Ul) == spec['n_u'], f'{spec["n_u"]} distinct U parts')
        check(all(partner[partner[i]] == i and partner[i] != i for i in range(len(Ul))), 'mirror pairs without fixed points')
        check(cert.get('row') == row and cert['u_digest'] == digest and cert['u_parts'] == len(Ul) and cert['representatives'] == reps,
              'certificate: row, U parts and representatives = those built here')
        check(len(reps) == spec['n_reps'] and set(cert['classes']) == {a + b for a, b in spec['classes']},
              f'certificate: {spec["n_reps"]} representatives and exactly the parity classes that occur')
        check(cert.get('cascade') == spec['cascade'], 'certificate: the cascade of lib/c1run.py')
        occur = [(jp, tp) for jp, tp in c1.CLASSES if ((jp == 'odd') != (tp == 'odd')) == (row == 'P146a')]
        check(sorted(occur) == sorted(spec['classes']), 'parity classes: T = j + 5 (P146a) or T = j + 4 (P146b)')
        for cls in spec['classes']:
            c = cls[0] + cls[1]
            Rg = region(row, 'Bj', cls)
            bind_region(row, Rg, c)
            s0, s1 = [tuple(str(x) for x in s) for s in Rg.sims]
            check(s1 == (s0[0], s0[2], s0[1]), f'{c}: the two similarities are exchanged by V1 <-> V2')
            for nm in spec['cascade']:
                Rn = region(row, nm, cls)
                check(Rn.pos(Rn.hd - 1), f'{c} {nm}: hd >= 1')
                if row == 'P146b_j1':
                    check(Rn.pos(Rn.Wd - Rn.ctx.gens()[2] - 1) and Rn.pos(Rn.Wd - Rn.ctx.gens()[3] - 1),
                          f'{c} {nm}: W >= n_{{L-1}}, W >= n_L (rho_bar >= 1, Lemma S99 applies)')
                else:
                    check(getattr(Rn, 'rho', None) is None, f'{c} {nm}: no rho for the top family')
        led.append(dict(id=f'{row}-SETUP', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                        what=f'{len(Ul)} U parts rebuilt; {len(reps)} mirror representatives; classes {sorted(a + b for a, b in spec["classes"])}; region facts'))
        print(f'SETUP passed ({time.time() - t00:.0f}s)', flush=True)
    todo = [cl for cl in spec['classes'] if run(cl[0] + cl[1])]
    if todo:
        lo, hi = rr or (0, len(reps))
        with Pool(workers, initializer=_init, initargs=(_ser(Ul), row)) as pool:
            for cls in todo:
                c = cls[0] + cls[1]
                C_ = cert['classes'][c]
                check(C_['failures'] == [], f'{c}: no failure listed')
                check(set(C_['region']) <= {f'{i}:{s}' for i in reps for s in (0, 1)} and
                      all(v in spec['cascade'] for v in C_['region'].values()), f'{c}: listed cases and regions valid')
                check(sum(C_['counts'].get(nm, 0) for nm in spec['cascade']) == 2 * len(reps) and C_['counts'].get('null', 0) == 0,
                      f'{c}: case count')
                check(all(C_['counts'].get(nm, 0) == sum(1 for v in C_['region'].values() if v == nm) for nm in spec['cascade'] if nm != 'Bj'),
                      f'{c}: counts = listed regions')
                items = [(i, s, C_['region'].get(f'{i}:{s}', 'Bj')) for i in reps[lo:hi] for s in (0, 1)]
                check(len(items) == 2 * (hi - lo) and len({(i, s_) for i, s_, _ in items}) == len(items), f'{c}: every case once')
                B = 60; t1 = time.time(); bad = []
                for b in pool.imap_unordered(_check, [(cls, items[k:k + B]) for k in range(0, len(items), B)]):
                    bad += b
                check(not bad, f'{c}: failing cases {bad[:5]}')
                led.append(dict(id=f'{row}-{c}', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                                what=f'(C1) for {len(items)} representative cases (= {2 * len(items)} cases with the mirror), class {c}'))
                print(f'{c}: {len(items)} representative cases verified ({time.time() - t1:.0f}s)', flush=True)
    if only is None:
        os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
        json.dump(led, open(os.path.join(R_, 'out', spec['ledger']), 'w'), indent=1)
        print(f'VERIFIED ({time.time() - t00:.0f}s)')
    else:
        print(f'PARTIAL CHECK PASSED for {only} (not a verification: no ledger written)')
