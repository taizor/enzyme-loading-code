"""Phase B (B1-B4, B7): kernel certificates of the modules of Theorem 7 and the research datasets.

    python3 review/generators/gen_module_certificates.py
writes review/certificates/modules.json (checked by review/verifiers/verify_modules.py) and the datasets
review/research/{MODULE_KERNELS,EFFECTIVE_FLUX_POLYTOPES,RANK_ONE_UPDATES,MULTIAFFINE_CERTIFICATES,MODULE_COEFFICIENTS,
MODE_SYMMETRIES,CRITICAL_EQUALITIES,FAILED_REDUCTIONS}.json. Reads nothing under code/.
"""
import json, os, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from modkernel import *

def js(z):
    return str(z) if isinstance(z, Fraction) else z

cert, kern, rank1, multi, coefs, crit, symm, failed = {}, {}, {}, {}, {}, {}, {}, []
for name in MODULES:
    for cl in MODES[name]:
        key = f'{name}/{"".join(cl) or "none"}'
        t0 = time.time()
        M = Module(name, cl)
        W = WEIGHT[name]
        co = kernel_polynomial(M, W)
        V = vertices(M)
        cn = [str(z) for z in M.cvars]; pn = [str(z) for z in M.pvars]
        table = {poly_str({m: 1}, cn).replace('1*', '', 1): poly_str(d, pn) for m, d in co.items()}
        mins, zeros = {}, {}
        for m, d in co.items():
            vals = [evaluate(d, p) for p in V]
            ms = poly_str({m: 1}, cn).replace('1*', '', 1)
            mins[ms] = js(min(vals))
            z = [list(p) for p, val in zip(V, vals) if val == 0]
            if z: zeros[ms] = z
        Rk = M.kernel()
        cert[key] = dict(module=name, clamped=list(cl), W=W, species=M.species, laws=[list(map(int, M.L.row(i))) for i in range(M.k)],
                         free=M.free, r=M.r, k=M.k, kernel_rows={s: str(list(Rk.row(i))) for i, s in enumerate(M.species)},
                         parameters=pn, variables=cn, n_vertices=len(V), coefficients=table, minimum=mins)
        kern[key] = dict(species=M.species, free_coordinates=M.free, steps=M.steps, laws=cert[key]['laws'], r=M.r, k=M.k,
                         kernel_rows=cert[key]['kernel_rows'],
                         factorization='(-1)^r e_r(M) prod x = prod_routes sigma * prod_steps D * det(L X R~(v, alpha)); '
                                       'kappa = det (S K~)[dep, dep] = (-1)^r prod sigma prod D (exact symbolic identity)')
        A0, st = rank_one_structure(M)
        rank1[key] = dict(A0=str(A0.tolist()), updates=[dict(step=list(s), c=None if c is None else str(list(c)),
                          w='sum_K v_K (e_K - e_P)') for s, c in st])
        nneg = sum(1 for v in mins.values() if Fraction(v) < 0)
        multi[key] = dict(W=W, n_coefficients=len(co), multiaffine=multiaffine_ok(M, co), n_vertices=len(V),
                          negative=nneg, minimum=js(min(Fraction(v) for v in mins.values())),
                          zero_at_some_vertex=len(zeros), seconds=round(time.time() - t0, 2))
        coefs[key] = dict(variables=cn, parameters=pn, coefficients=table)
        # critical equalities: coefficients that vanish at a vertex at the bound, and their sign just below it
        below = kernel_polynomial(Module(name, cl), Fraction(W) * Fraction(9, 10))
        crit[key] = dict(W=W, zero_at_vertex={m: dict(vertices=len(z), example=z[0]) for m, z in zeros.items()},
                         negative_at_W_times_9_10=sum(1 for d in below.values() if min(evaluate(d, p) for p in V) < 0))
        print(f'{key}: {len(co)} coefficients, {len(V)} vertices, negative {nneg}, zero at a vertex {len(zeros)} '
              f'({time.time() - t0:.1f}s)', flush=True)
        if nneg:
            failed.append(dict(module=key, W=W, reason='negative vertex value'))

# controls: the same test below the proved bounds (it must fail there)
controls = []
for name, W in [('3site', 1), ('3site', Fraction(19, 10)), ('2site', Fraction(9, 10)), ('prime', Fraction(9, 10)),
                ('convdual', Fraction(9, 10))]:
    M = Module(name, ()); co = kernel_polynomial(M, W); V = vertices(M)
    neg = {poly_str({m: 1}, [str(z) for z in M.cvars]).replace('1*', '', 1): js(min(evaluate(d, p) for p in V))
           for m, d in co.items() if min(evaluate(d, p) for p in V) < 0}
    controls.append(dict(module=name, W=js(Fraction(W)), negative=len(neg), example=dict(list(neg.items())[:3])))

# mode symmetries: Ka <-> Kb
for name in ('conv1', 'prime', 'convdual'):
    sw = lambda r: (dict(Ka='Kb', Kb='Ka').get(r[0], r[0]), r[1], r[2])
    auto = sorted(map(sw, MODULES[name])) == sorted(MODULES[name])
    ent = dict(swap_Ka_Kb_is_automorphism=auto)
    if auto:
        MA, MB = Module(name, ('Ka',)), Module(name, ('Kb',))
        coA, coB = kernel_polynomial(MA, WEIGHT[name]), kernel_polynomial(MB, WEIGHT[name])
        ent['mode_Kb_is_image_of_mode_Ka'] = relabel_image(MA, coA, MB, coB, dict(Ka='Kb', Kb='Ka'))
        M0 = Module(name, ()); co0 = kernel_polynomial(M0, WEIGHT[name])
        ent['mode_none_invariant'] = relabel_image(M0, co0, M0, co0, dict(Ka='Kb', Kb='Ka'))
        ent['saving'] = 'mode Kb follows from mode Ka (and none, KaKb map to themselves)'
    else:
        ent['reason'] = 'Ka acts on step 1 and Kb on step 2: no relabelling maps the module to itself'
    symm[name] = ent

poly = dict(
    definition='step S -> Q with kinase routes K and one phosphatase route P: D = sum_K beta_K + phi_P = sum_K phi_K + beta_P, '
               'v_K = J_K / D, J = phi - beta; alpha = f1 / sigma per route, independent of (phi, beta)',
    one_kinase=dict(set='(-1, 1)', vertices=[list(v) for v in step_vertices(1)], points_realized=realizability_checks(1)),
    two_kinases=dict(set='open hexagon |v_a| < 1, |v_b| < 1, |v_a + v_b| < 1', vertices=[list(v) for v in step_vertices(2)],
                     points_realized=realizability_checks(2)),
    exactness='the realizable set of (v, alpha) of a module is the product over steps of these open sets times (0, 1)^routes '
              '(necessity: |J_K| < D, |J_P| < D; sufficiency: explicit positive one-way fluxes with D = 1, '
              'review/lib/modkernel.py realize_step). Its closure is the product of the closed polytopes and [0, 1]^routes, so the '
              'hull is exact, not an outer bound: a negative vertex value would be a true failure of (I) near that vertex.')

out = os.path.join(R_, 'certificates', 'modules.json')
json.dump(dict(version='v2.5', note='kernel certificates of the modules of Theorem 7 (Phase B); checked by verify_modules.py',
               modules=cert), open(out, 'w'), indent=1, sort_keys=True)
rd = os.path.join(R_, 'research')
for fn, obj in [('MODULE_KERNELS', kern), ('EFFECTIVE_FLUX_POLYTOPES', poly), ('RANK_ONE_UPDATES', rank1),
                ('MULTIAFFINE_CERTIFICATES', multi), ('MODULE_COEFFICIENTS', coefs), ('MODE_SYMMETRIES', symm),
                ('CRITICAL_EQUALITIES', crit), ('FAILED_REDUCTIONS', dict(failed_modules=failed, controls_below_the_bound=controls,
                 not_reduced=['steps with more than one phosphatase route (none in Theorem 7)',
                              'modules with internal sharing (Theorem 12 assumes their certificates)',
                              'motifs of Sections 4-6 (shared enzymes along a path): not attempted in this phase']))]:
    json.dump(obj, open(os.path.join(rd, fn + '.json'), 'w'), indent=1, sort_keys=True)
print('written', out, 'and', rd)
