"""Independent verifier: the composition argument of Theorem 7 (Lemmas 8-10, the forest induction) checked on composed
networks by exact kernel determinants (Phase B, B5). Reads nothing under code/.

For every network below, built from its reactions (review/lib/compose.py):
  1. normalization: S K~ R~ = 0 and kappa = (-1)^r prod sigma prod D, as for the modules, so
     (-1)^r e_r prod x = prod sigma prod D * F with F = det(L X R~) for the composed network too: one sign rule for all;
  2. the identity of the lemma, exactly, as polynomials in all concentrations, v's and alphas, before the loading
     substitution of the connecting form y (x_y occurs with degree <= 1 in the upstream F, and only in y's law row of
     the standalone downstream F, whose coefficient of x_y is the clamped F):
       Lemma 8:  F = F_down^clamped * F_up|_{x_y=0} + F_down^standalone * dF_up/dx_y
       Lemma 9:  F = sum over S of F_down(S) * prod_{i in S} dF_i/dx_{y_i} * prod_{i not in S} F_i|_{x_{y_i}=0}
       Lemma 10: F = F_up|0 * prod_j F_j^c + dF_up/dx_y * (x_y prod_j F_j^c + sum_j gamma_j prod_{i != j} F_i^c)
     and for a chain of three modules the same identity with the two-module network as upstream part (induction);
  3. direct certificate: after x_E = u_E + sum of E's complexes (W = 1) for every enzyme, every coefficient of F is >= 0
     at every vertex of the closure of the realizable set (per step interval or hexagon, alphas in [0, 1]).
Writes review/out/ledger_composition.json.
"""
import json, os, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
from exact import check
from compose import Net, ring, names_of, F_flint, check_factorization_flint, min_vertex_flint, gen

UA = dict(fam={'A': ['A', 'Ap']}, r=[('E1', 'A', 'Ap'), ('P1', 'Ap', 'A')])
UB = dict(fam={'B': ['B', 'Bp']}, r=[('E2', 'B', 'Bp'), ('P3', 'Bp', 'B')])
U2 = dict(fam={'A': ['A', 'Ap', 'App']}, r=[('E1', 'A', 'Ap'), ('E1', 'Ap', 'App'), ('P1', 'App', 'Ap'), ('P1', 'Ap', 'A')])
D1 = dict(fam={'C': ['C', 'Cp']}, r=[('Ap', 'C', 'Cp'), ('P2', 'Cp', 'C')])
D1pp = dict(fam={'C': ['C', 'Cp']}, r=[('App', 'C', 'Cp'), ('P2', 'Cp', 'C')])
D2 = dict(fam={'G': ['G', 'Gp']}, r=[('Ap', 'G', 'Gp'), ('P4', 'Gp', 'G')])
G3 = dict(fam={'G': ['G', 'Gp']}, r=[('Cp', 'G', 'Gp'), ('P4', 'Gp', 'G')])
CV = dict(fam={'C': ['C', 'Cp']}, r=[('Ap', 'C', 'Cp'), ('Bp', 'C', 'Cp'), ('P2', 'Cp', 'C')])


def net(*parts, clamped=()):
    fam, r = {}, []
    for p in parts:
        fam.update(p['fam']); r += p['r']
    return Net(fam, r, clamped)


def split(F, x):
    check(F.degrees()[list(CTX.names()).index(x)] <= 1, 'the upstream F is affine in x_y')
    return F.subs({x: 0}), F.derivative(x)


def Fl(n, subst=False):
    return F_flint(n, CTX, subst)


led, rows = [], []
t0 = time.time()


def certify(name, N, F):
    mins, npts = min_vertex_flint(N, Fl(N, True), CTX)
    check(min(mins) >= 0, f'{name}: a coefficient is negative at a vertex')
    rows.append(dict(network=name, species=N.N, k=N.k, coefficients=len(mins), vertices=npts,
                     zero_minima=sum(1 for m in mins if m == 0)))
    print(f'{name:34s} N={N.N:2d} k={N.k} {len(mins):6d} coefficients >= 0 at {npts} vertices ({time.time() - t0:.0f}s)', flush=True)


# Lemma 8: single -> single, and dual (top form) -> single
for name, up, dn, y in [('L8: single -> single', UA, D1, 'Ap'), ('L8: dual (top form) -> single', U2, D1pp, 'App')]:
    N, U = net(up, dn), net(up)
    CTX = ring(names_of(N))
    check_factorization_flint(N, CTX)
    FU0, FU1 = split(Fl(U), f'x_{y}')
    Dc, Ds = Fl(net(dn, clamped=(y,))), Fl(net(dn))
    check((Ds - gen(CTX, f'x_{y}') * Dc).degrees()[list(CTX.names()).index(f'x_{y}')] == 0, 'standalone = x_y * clamped + gamma')
    F = Fl(N)
    check(F == Dc * FU0 + Ds * FU1, f'{name}: identity of Lemma 8')
    certify(name, N, F)
led.append(dict(id='COMP-L8', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                what='Lemma 8 as an exact identity of kernel determinants (single and dual upstream), sign +'))

# Lemma 10: one form driving two modules
N, U = net(UA, D1, D2), net(UA)
CTX = ring(names_of(N))
check_factorization_flint(N, CTX)
x = gen(CTX, 'x_Ap'); FU0, FU1 = split(Fl(U), 'x_Ap')
c1, s1 = Fl(net(D1, clamped=('Ap',))), Fl(net(D1))
c2, s2 = Fl(net(D2, clamped=('Ap',))), Fl(net(D2))
g1, g2 = s1 - x * c1, s2 - x * c2
ix = list(CTX.names()).index('x_Ap')
check(g1.degrees()[ix] == 0 and g2.degrees()[ix] == 0, 'gamma_j free of x_y')
F = Fl(N)
check(F == FU0 * c1 * c2 + FU1 * (x * c1 * c2 + g1 * c2 + g2 * c1), 'identity of Lemma 10')
certify('L10: single -> two singles', N, F)
led.append(dict(id='COMP-L10', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                what='Lemma 10 (one form driving two modules) as an exact identity, before the substitution of y'))

# Lemma 9: two inputs of conv1 from two single cycles
N, U, V = net(UA, UB, CV), net(UA), net(UB)
CTX = ring(names_of(N))
check_factorization_flint(N, CTX)
A0, A1 = split(Fl(U), 'x_Ap'); B0, B1 = split(Fl(V), 'x_Bp')
rhs = CTX.from_dict({})
for sa, pa in ((0, A0), (1, A1)):
    for sb, pb in ((0, B0), (1, B1)):
        cl = tuple(e for e, s_ in (('Ap', sa), ('Bp', sb)) if not s_)
        rhs += Fl(net(CV, clamped=cl)) * pa * pb
F = Fl(N)
check(F == rhs, 'identity of Lemma 9 (four input modes)')
certify('L9: two singles -> conv1', N, F)
led.append(dict(id='COMP-L9', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                what='Lemma 9 with two inputs into conv1: the four modes D(S), exact identity, sign +'))

# forest induction: a chain of three modules, the two-module network as the upstream part
N, AC = net(UA, D1, G3), net(UA, D1)
CTX = ring(names_of(N))
check_factorization_flint(N, CTX)
P0, P1 = split(Fl(AC), 'x_Cp')
F = Fl(N)
check(F == Fl(net(G3, clamped=('Cp',))) * P0 + Fl(net(G3)) * P1, 'induction step (chain of three)')
certify('induction: single -> single -> single', N, F)
led.append(dict(id='COMP-FOREST', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                what='induction step: Lemma 8 with a two-module upstream part (chain of three), exact identity'))
# second implementation of the module kernels: the network code (python-flint) against review/lib/modkernel.py (sympy)
from modkernel import Module, MODULES, MODES
from compose import to_flint
nm = 0
for name in MODULES:
    for cl in MODES[name]:
        M = Module(name, cl)
        N = Net({'C': M.forms}, MODULES[name], cl)
        CTX = ring(names_of(N))
        check_factorization_flint(N, CTX)
        check(Fl(N) == to_flint(M.kernel_det(), CTX), f'{name}/{cl}: the two implementations of the kernel determinant agree')
        nm += 1
led.append(dict(id='COMP-MOD2', status='INDEPENDENT_EXACT_RECOMPUTATION_VERIFIED',
                what=f'second implementation (polynomial arithmetic, python-flint): kernel, kappa and F of all {nm} module modes agree'))
print(f'second implementation: {nm} module modes agree ({time.time() - t0:.0f}s)', flush=True)
led.append(dict(id='COMP-DIRECT', status='INDEPENDENT_CERTIFICATE_VERIFIED',
                what=f'direct (I) certificates at W = 1 of the {len(rows)} composed networks: ' + '; '.join(
                    f"{r['network']} ({r['coefficients']} coefficients, {r['vertices']} vertices)" for r in rows)))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_composition.json'), 'w'), indent=1)
json.dump(rows, open(os.path.join(R_, 'out', 'composition_networks.json'), 'w'), indent=1)
print(f'VERIFIED: Lemmas 8, 9, 10 and the induction step as exact identities; {len(rows)} composed networks certified '
      f'({time.time() - t0:.0f}s)')
