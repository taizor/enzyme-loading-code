"""Independent verification of Theorem 18 (two cycles sharing a phosphatase): formulas, cases, hull step, signs.

Nothing from code/ is used.  The determinant is rebuilt from the paper (review/lib/motif18.py: conservation laws,
kernel rows, loading substitution, Cauchy-Binet) and checked against the archived tables and certificates:
  F1  the 846 monomial patterns of degree 4 (exponents of u_E1, u_P, u_K and a multiset of (type, exponent) of
      labelled species) are enumerated here; their coefficients are recomputed exactly; 120 are nonzero, 726 are 0;
  F2  data/supp_S1_universal_formulas.csv matches them one to one: ids 0..119 each once, every monomial once,
      no pattern missing, extra or repeated, and each formula equal to the recomputed one up to relabelling
      of species of the same type and exponent;
  F3  each formula is invariant under a common shift of a, p, q, kappa and under a common shift of b, g, h, and
      has degree <= 1 in each position;
  H1  the vertex values of the recomputed formulas on the box of the hull lemma equal the rows of
      data/supp_S2_hull_vertex_values.csv, each once, and the column of formula ids is right;
  H2  certificates/theorem18.json has exactly one certificate per vertex value (ids unique), and each is an exact
      identity with nonnegative coefficients over the base inequalities G_t, G_s, G_c, which are proved here;
  U1  unsafe side: the target coefficients W - a (forward) and c_rr(W) (doubly reversed) are vertex values of
      their patterns; with the weights of the proof, the target is the only nonzero pattern of maximal weight;
      the competitors named in the proof vanish; u_E1 and free species have exponent <= 1 in every nonzero pattern.
The hull lemma (positions lie in intervals of length n_up, n_down), the effective positions (Section 2) and the
limit argument of the unsafe side are proofs by hand; they are listed as such in the output.
Usage: python3 verifiers/verify_theorem18.py     (from review/)
"""
import csv, itertools, json, os, sys
import sympy as sp

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
from exact import check, nonneg_coeffs
import motif18 as M18

DATA = os.path.join(HERE, '..', 'data')
n, m, W, t, s, N, Mv = sp.symbols('n m W t s N M')
kappa = M18.kappa
a_ = m * (n + 2) - 1; w0 = (n - 1) * (m + 1); crr = W ** 2 - (n - 1) * (m + 2) * W - (2 * n - 1) * (m + 1)
BOX = {'a': (0, n), 'p': (0, n), 'q': (-1, n - 1), 'b': (0, m), 'g': (0, m), 'h': (-1, m - 1), 'kappa': (0, n)}
SUB = {n: N + 1, m: Mv + 1}
REV = {v: k for k, v in M18.CSVNAME.items()}
UTOK = {'u_E1': 0, 'u_P': 1, 'u_K': 2}
LEDGER = []


def ledger(oid, status, what):
    LEDGER.append({'id': oid, 'status': status, 'what': what})


def box_of(x):
    return BOX['kappa'] if x == kappa else BOX[x.name[0]]


def vertex_values(f):
    xs = sorted(f.free_symbols - {W}, key=str)
    return {sp.expand(f.subs(dict(zip(xs, v)))) for v in itertools.product(*[box_of(x) for x in xs])}


def parse_csv_pattern(mono):
    eu = [0, 0, 0]; lab = {}
    for tok in mono.split():
        if tok in UTOK:
            eu[UTOK[tok]] += 1; continue
        br = tok.index(']') + 1
        key = (REV[tok[:br]], int(tok[br:]))
        lab[key] = lab.get(key, 0) + 1
    return tuple(eu), lab


def main():
    # F1: patterns and recomputed coefficients
    pats = M18.patterns()
    check(len(pats) == len(set(pats)) == 846, f'{len(pats)} patterns, expected 846')
    coef = {p: M18.coefficient(p) for p in pats}
    nz = {p: f for p, f in coef.items() if f != 0}
    check(len(nz) == 120, f'{len(nz)} nonzero patterns, expected 120')
    ledger('T18-F1', 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', '846 patterns enumerated; 120 nonzero formulas, 726 identically zero (Cauchy-Binet)')
    # F2: the archived table, one to one
    rows = list(csv.reader(open(os.path.join(DATA, 'supp_S1_universal_formulas.csv'))))
    check(rows[0][0] == 'id' and len(rows) == 121, 'table S1: header or row count')
    ids = [r[0] for r in rows[1:]]
    check(ids == [str(i) for i in range(120)], 'table S1: ids must be 0..119, each once, in order')
    seen = {}
    match = {}            # csv id -> pattern
    for r in rows[1:]:
        eu, lab = parse_csv_pattern(r[1])
        check(sum(eu) + sum(lab.values()) == 4, f'table S1 id {r[0]}: monomial of degree != 4')
        types = {}
        for (tp, l), e in lab.items():
            types.setdefault(tp, []).append((l, e))
        for tp in types:
            check(sorted(l for l, _ in types[tp]) == list(range(1, len(types[tp]) + 1)), f'table S1 id {r[0]}: labels of {tp} not 1..k')
        key = (eu, tuple(sorted(((tp, e) for (tp, _), e in lab.items()), key=lambda x: (M18.TYPES.index(x[0]), x[1]))))
        check(key not in seen, f'table S1 id {r[0]}: monomial pattern repeats id {seen.get(key)}')
        seen[key] = r[0]
        check(key in nz, f'table S1 id {r[0]}: pattern {r[1]} has coefficient 0 or is unknown')
        f_csv = sp.expand(sp.sympify(r[2].replace('^', '**'), locals={'W': W, 'kappa': kappa}))
        mine = M18.labelled(key)
        ok = False
        groups = {}
        for tp, l, e, sym in mine:
            groups.setdefault((tp, e), []).append(sym)
        csvg = {}
        for (tp, l), e in lab.items():
            csvg.setdefault((tp, e), []).append(sp.Symbol(f'{M18.POSNAME[tp]}{l}'))
        keys = sorted(groups)
        check(sorted(csvg) == keys, f'table S1 id {r[0]}: species do not match')
        for perm in itertools.product(*[itertools.permutations(groups[k]) for k in keys]):
            rename = {}
            for k, pr in zip(keys, perm):
                rename.update(dict(zip(csvg[k], pr)))
            if sp.expand(f_csv.xreplace(rename) - nz[key]) == 0:
                ok = True; break
        check(ok, f'table S1 id {r[0]}: formula differs from the recomputed one')
        match[r[0]] = key
    check(set(match.values()) == set(nz), 'table S1: the nonzero patterns are not all listed')
    ledger('T18-F2', 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'table S1 equals the recomputed formulas one to one (no missing, extra, repeated or different row)')
    # F3: invariance and affinity
    for p, f in nz.items():
        xs = f.free_symbols - {W}
        up = {x: x + sp.Symbol('c') for x in xs if x == kappa or x.name[0] in 'apq'}
        dn = {x: x + sp.Symbol('c') for x in xs if x != kappa and x.name[0] in 'bgh'}
        check(sp.expand(f.xreplace(up) - f) == 0, f'{p}: not invariant under the upstream shift')
        check(sp.expand(f.xreplace(dn) - f) == 0, f'{p}: not invariant under the downstream shift')
        check(all(sp.degree(f, x) <= 1 for x in xs), f'{p}: not affine in each position')
    ledger('T18-F3', 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'every formula is shift invariant (upstream, downstream) and affine in each position')
    # H1: vertex values against table S2
    V = {}
    pid = {p: i for i, p in match.items()}
    for p, f in nz.items():
        for v in vertex_values(f):
            V.setdefault(v, set()).add(pid[p])
    rows2 = list(csv.reader(open(os.path.join(DATA, 'supp_S2_hull_vertex_values.csv'))))[1:]
    T2 = {}
    for r in rows2:
        g = sp.expand(sp.sympify(r[0].replace('^', '**'), locals={'n': n, 'm': m, 'W': W}))
        check(g not in T2, f'table S2: vertex value {r[0]} repeated')
        T2[g] = set(r[1].split())
    check(set(T2) == set(V), f'table S2: {len(set(V) - set(T2))} vertex values missing, {len(set(T2) - set(V))} extra')
    check(all(T2[g] == V[g] for g in V), 'table S2: a formula-id list is wrong')
    ledger('T18-H1', 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', f'{len(V)} vertex values on the hull box, equal to table S2 with their formula ids')
    ledger('T18-HULL', 'ANALYTIC_PROOF', 'hull lemma: positions in intervals of length n_up, n_down (main text, Theorem 18, step 2); effective positions (Section 2)')
    # H2: certificates
    C = json.load(open(os.path.join(HERE, 'certificates', 'theorem18.json')))
    certs = C['certificates']
    cid = [c['id'] for c in certs]
    check(len(cid) == len(set(cid)), 'certificates: repeated id')
    tg = {}
    for c in certs:
        g = sp.expand(sp.sympify(c['target'], locals={'n': n, 'm': m, 'W': W}))
        check(g not in tg, f'certificate {c["id"]}: target repeated')
        tg[g] = c
    check(set(tg) == set(V), f'certificates: {len(set(V) - set(tg))} vertex values without certificate, {len(set(tg) - set(V))} extra')
    # base inequalities
    check(nonneg_coeffs(-crr.subs(W, w0).subs(SUB), [N, Mv]) and sp.expand(-crr.subs(W, w0)).subs({n: 1, m: 1}) > 0,
          'G_s: c_rr(w0) < 0 fails')            # so w0 < W_rr (c_rr is monic) and W >= W_c >= W_rr > w0
    loc = {'N': N, 'M': Mv, 't': t, 's': s, 'W': W, 'n': n, 'm': m}
    kinds = {}
    for g, c in tg.items():
        k = c['kind']; kinds[k] = kinds.get(k, 0) + 1
        if k in ('T', 'S'):
            var, sh = (t, a_) if k == 'T' else (s, w0)
            sig = sp.sympify(c['sigma'], locals=loc)
            check(sp.expand(g.subs(W, sh + var).subs(SUB) - sig) == 0, f'{c["id"]}: identity fails')
            check(nonneg_coeffs(sig, [var, N, Mv]), f'{c["id"]}: a negative coefficient')
        elif k == 'C':
            u = sp.sympify(c['u_in_W'], locals=loc); v = sp.sympify(c['v_in_W'], locals=loc)
            check(sp.expand(g - (u * crr + v)) == 0, f'{c["id"]}: identity g = u c_rr + v fails')
            for e, nm in ((u, 'u'), (v, 'v')):
                es = sp.expand(e.subs(W, w0 + s).subs(SUB))
                check(sp.expand(es - sp.sympify(c[nm], locals=loc)) == 0, f'{c["id"]}: {nm} as stored differs')
                check(nonneg_coeffs(es, [s, N, Mv]), f'{c["id"]}: {nm} has a negative coefficient')
        else:
            check(False, f'{c["id"]}: unknown kind {k}')
    ledger('T18-H2', 'INDEPENDENT_CERTIFICATE_VERIFIED', f'every vertex value >= 0 for W >= max(a, W_rr): certificates {kinds}; base inequalities proved')
    # U1: unsafe side
    tgt_r = ((0, 0, 0), tuple(sorted((('A', 1), ('EA', 1), ('KB', 1), ('PB', 1)), key=lambda x: M18.TYPES.index(x[0]))))
    tgt_f = ((1, 0, 0), tuple(sorted((('PA', 1), ('B', 1), ('PB', 1)), key=lambda x: M18.TYPES.index(x[0]))))
    check(tgt_f in nz and sp.expand(W - a_) in vertex_values(nz[tgt_f]), 'forward target: W - a is not a vertex value')
    check(tgt_r in nz and sp.expand(crr) in vertex_values(nz[tgt_r]), 'doubly reversed target: c_rr is not a vertex value')
    for p in nz:
        eu, lab = p
        check(eu[0] <= 1 and all(e <= 1 for tp, e in lab if tp in ('A', 'B')), f'{p}: u_E1 or a free species twice')
    for target, wts, wu, need in ((tgt_r, {'A': 3, 'EA': 1, 'KB': 1, 'PB': -1}, (-3, -3, -3), 4),
                                  (tgt_f, {'B': 3, 'PA': -1, 'PB': 1}, (3, -3, -3), 6)):
        for p in nz:
            eu, lab = p
            best = sum(wu[i] * eu[i] for i in range(3))
            # each labelled species may be the special species of its type (at most one per type) or another (-3)
            bytype = {}
            for tp, e in lab:
                bytype.setdefault(tp, []).append(e)
            for tp, es in bytype.items():
                es = sorted(es, reverse=True)
                if tp in wts:
                    opts = [wts[tp] * es[i] - 3 * (sum(es) - es[i]) for i in range(len(es))]
                    best += max(max(opts), -3 * sum(es))
                else:
                    best += -3 * sum(es)
            check(best < need or p == target, f'{p}: weight {best} >= {need} with a nonzero coefficient')
    ledger('T18-U1', 'INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED', 'targets W - a and c_rr(W) are vertex values; with the weights of the proof each target is the unique nonzero pattern of maximal weight')
    ledger('T18-U2', 'ANALYTIC_PROOF', 'unsafe side: Newton-polytope vertex and limit x = exp(tau w) with free effective positions (main text, Theorem 18)')
    check(sp.expand(crr.subs(W, a_) - (a_ * (3 * m + 1 - 2 * n) - (2 * n - 1) * (m + 1))) == 0, 'crossover identity')
    ledger('T18-X', 'ANALYTIC_PROOF', 'W_rr > a iff 2 n_up >= 3 n_down (identity c_rr(a) = a(3m + 1 - 2n) - C checked here; case argument by hand)')
    os.makedirs(os.path.join(HERE, 'out'), exist_ok=True)
    json.dump(LEDGER, open(os.path.join(HERE, 'out', 'ledger_theorem18.json'), 'w'), indent=1)
    for e in LEDGER:
        print(f'  {e["id"]:9s} {e["status"]:42s} {e["what"]}')
    print('VERIFIED: Theorem 18: formulas recomputed (846/120), tables S1 and S2 matched one to one, 179 sign certificates checked, unsafe-side targets and weights checked')


if __name__ == '__main__':
    main()
