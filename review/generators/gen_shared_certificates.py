"""v2.6 (B9-B11): certificates of the shared-enzyme motifs (Proposition 11, Corollary 26, Proposition 16) by the general
kernel reduction, and the datasets SHARED_ENZYME_KERNELS, FLUX_DIRECTION_DOMAINS, ALGEBRAIC_THRESHOLDS,
CRITICAL_FACE_STRUCTURE, SHARED_MOTIF_DOMINANCE.

    python3 review/generators/gen_shared_certificates.py
writes review/certificates/shared.json (checked, never trusted, by review/verifiers/verify_shared.py) and review/research/.
"""
import hashlib, json, os, sys, time
from fractions import Fraction
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import numpy as np
import sympy as sp
from shared import *
from compose import ring, names_of

cert, kern, dirs, crit, dom = {}, {}, {}, {}, {}
Wsym = sp.Symbol('W')
for name, cl, rule in CASES:
    t0 = time.time()
    key = f'{name}/{"".join(cl) or "none"}'
    N = network(name, cl); ctx = ring(names_of(N) + ['W'])
    F = F_W(N, ctx); tab, pn, cn = coefficient_table(N, F, ctx)
    plan = plan_for(name, N)
    res, vals, pts, keys = certify_plan(N, tab, plan)
    text = canonical(tab, pn, cn)
    cert[key] = dict(motif=name, clamped=list(cl), rule=rule, species=N.species, free=N.free, r=N.r, k=N.k,
                     parameters=pn, variables=cn, n_coefficients=len(tab), sha256=hashlib.sha256(text.encode()).hexdigest(),
                     plan=[dict(label=r['label'], W=str(r['W']), points=r['points'], negative=r['negative'],
                                zero=sorted(mono_name(keys[i], cn) for i in r['zero'])) for r in res])
    Rk = N.kernel()
    kern[key] = dict(routes=MOTIFS[name]['routes'], families=MOTIFS[name]['fam'], clamped=list(cl), species=N.species,
                     laws=[list(map(int, N.L.row(i))) for i in range(N.k)], free=N.free, r=N.r, k=N.k,
                     kernel_rows={s: str(list(Rk.row(i))) for i, s in enumerate(N.species)},
                     loading='x_E = u_E + W * (sum of all complexes of E, over every family it acts on)',
                     normalization='(-1)^r e_r prod x = prod sigma prod D * F (General Kernel Reduction Lemma; kappa checked)',
                     coefficients=text if len(text) < 400000 else f'{len(text)} characters; sha256 {cert[key]["sha256"]}')
    # sharpness of the vertex test and the critical coefficients (W left symbolic)
    crit[key] = []
    for r, (label, vp, W) in zip(res, plan):
        for i in r['zero']:
            cols = [j for j, p in enumerate(pts) if p[:len(N.v)] in {tuple(v) for v in vp}]
            sg = exact_signs(vals[i:i + 1, cols, :], W)[0]
            zc = [cols[j] for j in np.where(sg == 0)[0]]
            polys = sorted({tuple(int(c) for c in vals[i, j, :]) for j in zc})
            crit[key].append(dict(pattern=label, W=str(W), coefficient=mono_name(keys[i], cn), zero_points=len(zc),
                                  polynomials_in_W=[str(sp.factor(sum(c * Wsym ** k for k, c in enumerate(p)))) for p in polys]))
    print(f'{key}: {len(tab)} coefficients; ' + '; '.join(f'{r["label"]} W={r["W"]}: {r["points"]} points, neg {r["negative"]}, '
          f'zero {len(r["zero"])}' for r in res[:3]) + (' ...' if len(res) > 3 else '') + f' ({time.time() - t0:.0f}s)', flush=True)
    # thresholds of the vertex test per pattern (numerical bisection, labelled as such)
    if name in ('sharedP31', 'sharedPdd', 'sibP', 'parallelP'):
        th = []
        for label, vp, W in plan if name == 'sharedP31' else [(lbl, vp, W) for lbl, vp, W in plan]:
            cols = [j for j, p in enumerate(pts) if p[:len(N.v)] in {tuple(v) for v in vp}]
            V = vals[:, cols, :].astype(float)
            ok = lambda w: (sum(V[..., k] * w ** k for k in range(V.shape[-1])) >= -1e-9 * (1 + w) ** V.shape[-1]).all()
            lo, hi = 0.0, 20.0
            if ok(lo):
                th.append(dict(pattern=label, threshold='<= 0 (no positive bound needed)')); continue
            for _ in range(50):
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if ok(mid) else (mid, hi)
            th.append(dict(pattern=label, threshold_numerical=round(hi, 6), certified_at=str(W)))
        dom[key] = th
os.makedirs(os.path.join(R_, 'research'), exist_ok=True)
json.dump(dict(version='v2.6', cases=cert), open(os.path.join(R_, 'certificates', 'shared.json'), 'w'), indent=1, sort_keys=True)
rd = os.path.join(R_, 'research')
json.dump(kern, open(os.path.join(rd, 'SHARED_ENZYME_KERNELS.json'), 'w'), indent=1)
json.dump(crit, open(os.path.join(rd, 'CRITICAL_FACE_STRUCTURE.json'), 'w'), indent=1)
json.dump(dict(note='threshold of the vertex test (smallest W with every coefficient >= 0 at every vertex of the pattern box), '
                    'found by floating-point bisection: research data, not a proof; the proofs are the exact checks at the '
                    'certified W', thresholds=dom), open(os.path.join(rd, 'SHARED_MOTIF_DOMINANCE.json'), 'w'), indent=1)
print('written certificates/shared.json and research/{SHARED_ENZYME_KERNELS,CRITICAL_FACE_STRUCTURE,SHARED_MOTIF_DOMINANCE}.json')
