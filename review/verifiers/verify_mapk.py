"""Independent verifier of the three steady states of the MAPK switch (Section 7, Table 4).

Reads the model (data/counterexample_mapk_*.json) and the certificate (certificates/mapk_*_states.json) and
checks, in exact rational arithmetic (fractions.Fraction only; no numerical library, nothing from code/):
  1. the model: every rate constant > 0; for the variant with equal affinities, the products of k+/k- over the
     four reactions of each cycle are equal;
  2. for each state, with z0 the centre, r the radius and R the preconditioner of the certificate, the Krawczyk
     inclusion |R F(z0)| + (|I - R J(z0)| + |R| E) r 1 < r 1, so the box contains exactly one steady state
     (J is affine in z because mass action is quadratic here, so E = sum_i |dJ/dz_i| r bounds J - J(z0) on the box);
  3. the boxes are pairwise disjoint and every concentration is positive on them;
  4. with H of the certificate, Q(z) = -(J(z)^T H + H J(z)) is strictly diagonally dominant with positive diagonal
     on the whole box, hence positive definite; H is nonsingular and its number of negative eigenvalues
     (Sylvester's law, by exact LDL^T) is 0, 1 and 0; by the inertia theorem of Ostrowski and Schneider the states
     are a stable node, a saddle with one unstable eigenvalue (and none on the imaginary axis), and a stable node;
  5. every enzyme loading (bound over free) is below 1 on the saddle's box.
The certificate only supplies the centres, the radius and the matrices R and H; every inequality is recomputed here.
Usage: python3 verifiers/verify_mapk.py [thermo|sharedP ...]   (run from review/; default both)
"""
import json, os, sys
from fractions import Fraction as Q

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lib'))
from exact import check

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def model(name):
    d = json.load(open(os.path.join(HERE, '..', 'data', f'counterexample_mapk_{name}.json')), parse_float=str)
    sp = d['species']; ix = {s: i for i, s in enumerate(sp)}
    reac = []          # (reactant indices, product indices, k)
    kp = [Q(str(v)) for v in d['kplus']]; km = [Q(str(v)) for v in d['kminus']]
    q = 0
    for e, a, b in d['conversions']:
        c = f'{e}:{a}'
        for ra, pa in (([e, a], [c]), ([c], [e, b])):
            reac.append(([ix[t] for t in ra], [ix[t] for t in pa], kp[q], km[q])); q += 1
    check(q == len(kp) == len(km), 'check failed: q == len(kp) == len(km)')
    return d, sp, ix, reac


def stoich(sp, reac):
    S = [[Q(0)] * len(reac) for _ in sp]
    for j, (ra, pa, _, _) in enumerate(reac):
        for i in ra: S[i][j] -= 1
        for i in pa: S[i][j] += 1
    return S


def rref_cols(M):
    """Pivot columns of M (exact)."""
    M = [row[:] for row in M]; piv = []; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    return piv


def inv(M):
    n = len(M); A = [row[:] + [Q(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return [row[n:] for row in A]


mm = lambda A, B: [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
T = lambda A: [list(c) for c in zip(*A)]


def check_model(name):
    d, sp, ix, reac = model(name)
    C = json.load(open(os.path.join(HERE, 'certificates', f'mapk_{name}_states.json')))
    N = len(sp)
    check(all(k > 0 for _, _, kf, kb in reac for k in (kf, kb)), 'nonpositive rate constant')
    # 1. affinities of the cycles: a cycle is the two conversions (four reactions) with the same substrate pair
    cyc = {}
    for q, (e, a, b) in enumerate(d['conversions']):
        cyc.setdefault(tuple(sorted((a, b))), []).append(q)
    aff = []
    for key, qs in cyc.items():
        if len(qs) != 2: continue
        prod = Q(1)
        for q in qs:
            for j in (2 * q, 2 * q + 1):
                prod *= reac[j][2] / reac[j][3]
        aff.append(prod if d['conversions'][qs[0]][1] == key[0] else 1 / prod)
    if name == 'thermo':
        check(len(set(aff)) == 1 and len(aff) == 5, f'cycle affinities differ: {aff}')
    # coordinates: z = x[rows]; x = xref + B (z - xref[rows]), the columns of B spanning the stoichiometric space
    S = stoich(sp, reac)
    rows = [ix[s] for s in C['rows']]
    cols = rref_cols(S)
    Bc = [[S[i][j] for j in cols] for i in range(N)]                    # basis of the column space of S
    Bc = mm(Bc, inv([Bc[i] for i in rows]))                           # normalized: B[rows] = I
    r = len(rows)
    check(r == len(cols), 'certificate coordinates do not match the rank')
    A = [S[i] for i in rows]
    # S = B A: the reduced system z' = A v(x(z)) has the same steady states as the full one on the class
    check(all(sum(Bc[i][k] * A[k][j] for k in range(r)) == S[i][j] for i in range(N) for j in range(len(reac))), 'check failed: all(sum(Bc[i][k] * A[k][j] for k in range(r)) == S[i][j] for')
    xref = [Q(str(v)) for v in d['x']]
    rad = Q(C['radius'])

    def X(z):
        return [xref[i] + sum(Bc[i][k] * (z[k] - xref[rows[k]]) for k in range(r)) for i in range(N)]

    def F(z):
        x = X(z); v = []
        for ra, pa, kf, kb in reac:
            a = kf; b = kb
            for i in ra: a *= x[i]
            for i in pa: b *= x[i]
            v.append(a - b)
        return [sum(A[k][j] * v[j] for j in range(len(v))) for k in range(r)]

    def J(z):
        x = X(z); G = [[Q(0)] * N for _ in reac]
        for j, (ra, pa, kf, kb) in enumerate(reac):
            for ids, k in ((ra, kf), (pa, -kb)):
                for t, i in enumerate(ids):
                    g = k
                    for u in ids[:t] + ids[t + 1:]: g *= x[u]
                    G[j][i] += g
        return mm(mm(A, G), Bc)

    absM = lambda M: [[abs(v) for v in row] for row in M]
    boxes = []; neg = []
    for st in C['states']:
        z0 = [Q(v) for v in st['z0']]; R = [[Q(v) for v in row] for row in st['R']]; H = [[Q(v) for v in row] for row in st['H']]
        J0 = J(z0)
        # J is affine in z: its exact derivative along e_i is J(z0 + e_i) - J(z0)
        E = [[Q(0)] * r for _ in range(r)]
        for i in range(r):
            zi = z0[:]; zi[i] += 1; Ji = J(zi)
            E = [[E[a][b] + abs(Ji[a][b] - J0[a][b]) * rad for b in range(r)] for a in range(r)]
        # 2. Krawczyk
        F0 = F(z0); RF = [sum(R[a][b] * F0[b] for b in range(r)) for a in range(r)]
        IRJ = [[Q(int(a == b)) - sum(R[a][k] * J0[k][b] for k in range(r)) for b in range(r)] for a in range(r)]
        Cm = [[abs(IRJ[a][b]) + sum(abs(R[a][k]) * E[k][b] for k in range(r)) for b in range(r)] for a in range(r)]
        bound = [abs(RF[a]) + sum(Cm[a]) * rad for a in range(r)]
        ratio = max(bound) / rad
        check(ratio < 1, f'Krawczyk inclusion fails: ratio {float(ratio)}')
        # 3. disjoint boxes, positive concentrations on the box
        check(all(max(abs(a - b) for a, b in zip(z0, zb)) > 2 * rad for zb in boxes), 'boxes overlap')
        boxes.append(z0)
        x0 = X(z0); xrad = [sum(abs(Bc[i][k]) for k in range(r)) * rad for i in range(N)]
        check(all(x0[i] - xrad[i] > 0 for i in range(N)), 'box not in the positive orthant')
        # 4. Lyapunov: Q(z) = -(J^T H + H J) diagonally dominant on the box
        Qm = [[-(sum(J0[k][a] * H[k][b] for k in range(r)) + sum(H[a][k] * J0[k][b] for k in range(r))) for b in range(r)] for a in range(r)]
        Qe = [[sum(E[k][a] * abs(H[k][b]) for k in range(r)) + sum(abs(H[a][k]) * E[k][b] for k in range(r)) for b in range(r)] for a in range(r)]
        check(all(H[a][b] == H[b][a] for a in range(r) for b in range(r)), 'H not symmetric')
        margin = min(Qm[a][a] - Qe[a][a] - sum(abs(Qm[a][b]) + Qe[a][b] for b in range(r) if b != a) for a in range(r))
        check(margin > 0, 'Q not diagonally dominant on the box')
        # inertia of H by exact LDL^T
        M = [row[:] for row in H]; nn = 0
        for i in range(r):
            p = M[i][i]; check(p != 0, 'zero pivot')
            nn += p < 0
            for a in range(i + 1, r):
                f = M[a][i] / p
                for b in range(i + 1, r):
                    M[a][b] -= f * M[i][b]
        check(nn == st['negative_eigenvalues_of_H'], 'inertia differs from the certificate')
        neg.append(nn)
        # 5. loadings on the box (upper bound of bound over lower bound of free)
        if nn == 1:
            for e in sorted(set(e for e, a, b in d['conversions'])):
                cpx = [ix[s] for s in sp if s.startswith(e + ':')]
                up = sum(x0[i] + xrad[i] for i in cpx); lo = x0[ix[e]] - xrad[ix[e]]
                check(up < lo, f'loading of {e} not below 1 at the saddle')
        print(f'  {name}: state with {nn} negative eigenvalue(s) of H: Krawczyk ratio {float(ratio):.3g}, Lyapunov margin {float(margin):.3g}')
    check(sorted(neg) == [0, 0, 1], f'inertias {neg}')
    print(f'  {name}: three disjoint positive boxes, each with one steady state: two stable, one saddle with one unstable eigenvalue; saddle loadings < 1')


if __name__ == '__main__':
    for nm in (sys.argv[1:] or ['thermo', 'sharedP']):
        check_model(nm)
    os.makedirs(os.path.join(HERE, 'out'), exist_ok=True)
    json.dump([{'id': 'MAPK-1', 'status': 'INDEPENDENT_CERTIFICATE_VERIFIED',
                'what': 'Section 7, Table 4: three steady states (stable, saddle, stable) for both rate-constant sets'}],
              open(os.path.join(HERE, 'out', 'ledger_mapk.json'), 'w'), indent=1)
    print('VERIFIED: MAPK switch (Table 4): three steady states certified independently of code/')
