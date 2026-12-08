import sys, json, time
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K, rise as RS
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
GM = set(gc['types']['mid']['generators'])
V = RS.V
rows = {'KU': set(), 'PU': set(), 'KP': set()}
for r in db['types']['mid']:
    if r['id'] in GM and K.ncols(r) == 2:
        E = K.s53(r)
        if any((x, y) in E for x in K.L1 for y in K.L2):
            M = sp.Matrix(9, 9, lambda i, j: sp.sympify(E.get((K.L1[i], K.L2[j]), 0)))
            l = (sp.Matrix([list(V)]) * M).applyfunc(sp.expand)
            for i, lab in enumerate(('KU', 'PU', 'KP')):
                row = tuple(l[3 * i:3 * i + 3])
                if any(x != 0 for x in row):
                    rows[lab].add(row)
print({k: len(v) for k, v in rows.items()})
t0 = time.time()
fail = []
for par in (0, 1):
    S = RS.setup(par)
    two, Ah, Rn, Xh, Dh, Wv = S['two'], S['Ah'], S['Rn'], S['Xh'], S['Dh'], S['W']
    assert RS.nonneg(Dh) and RS.nonneg(Ah)
    for row in rows['KU']:
        L = [RS.linear(x) for x in row]                       # kt, pt, kp
        C = [{s: RS.tofl(c, S) for s, c in l.items()} for l in L]
        def val(pt, cv, Dp, Pp):                              # pt: (Y1, Y2) times two; cv = c; Dp: (D1, D2) times two; Pp: (p, Q1, Q2) times two
            out = []
            for c in C:
                v = c[V[0]] * two + c[V[1]] * pt[0] + c[V[2]] * pt[1] + c[V[3]] * cv * two + c[V[4]] * Dp[0] + c[V[5]] * Dp[1] \
                    + c[V[6]] * Pp[0] + c[V[7]] * Pp[1] + c[V[8]] * Pp[2]
                out.append(v)
            return out
        def ray(Dp, Pp):
            return [c[V[4]] * Dp[0] + c[V[5]] * Dp[1] + c[V[6]] * Pp[0] + c[V[7]] * Pp[1] + c[V[8]] * Pp[2] for c in C]
        def ok(kt, pt_, kp, strict):
            conds = [Xh * (Wv + 1) * kt - Dh * kp, Xh * (Wv + 1) * kt + Dh * kp, Xh * kt - Dh * pt_, Xh * kt + Dh * pt_]
            if strict: conds.append(kt - 1)
            return [RS.nonneg(x) for x in conds]
        zero = (0 * RS.one, 0 * RS.one)
        z3 = (0 * RS.one,) * 3
        for vx in S['verts']:
            # dead prefix (S145): kt >= 1 (times two: kt - two >= 0)
            kt, pt_, kp = val(vx, 0, zero, z3)
            r = ok(kt, pt_, kp, False) + [RS.nonneg(kt - two)]
            if not all(r): fail.append(('dead', par, row, r))
            for cv in (1, -1):
                for s in (1, -1):
                    kt, pt_, kp = val(vx, cv, (Ah, s * Rn), z3)      # K-live, cone vertex D = (A, s rho A)
                    r = ok(kt, pt_, kp, False) + [RS.nonneg(kt)]
                    if not all(r): fail.append(('K', par, row, cv, s, r))
                    kt, pt_, kp = val(vx, 0, zero, (cv * two, s * Rn, Ah))   # P-live: p = +-1, Q = (s rho A, A)
                    r = ok(kt, pt_, kp, False) + [RS.nonneg(kt)]
                    if not all(r): fail.append(('P', par, row, cv, s, r))
        for s in (1, -1):
            kt, pt_, kp = ray((Ah, s * Rn), z3)
            if not all(ok(kt, pt_, kp, False)): fail.append(('Kray', par, row, s))
            kt, pt_, kp = ray(zero, (0 * RS.one, s * Rn, Ah))
            if not all(ok(kt, pt_, kp, False)): fail.append(('Pray', par, row, s))
print(len(fail), 'failures', f'{time.time() - t0:.0f}s')
from collections import Counter
print(Counter(f[0] for f in fail))
for f in fail[:6]: print(f)

# mirror: PU rows from KU rows
f_, y1, y2, c, D1, D2, pp, Q1, Q2 = V
Ssub = {f_: f_, y1: y2, y2: y1, c: pp, D1: Q2, D2: Q1, pp: c, Q1: D2, Q2: D1}
KUs = rows['KU']; PUs = rows['PU']
for conv in ('swap', 'keep'):
    img = set()
    for kt, pt, kp in KUs:
        k2 = [sp.expand(x.subs(Ssub, simultaneous=True)) for x in (kt, pt, kp)]
        img.add((k2[1], k2[0], k2[2]) if conv == 'swap' else tuple(k2))
    print(conv, img == PUs, len(img & PUs))
# KP rows
failb = 0
for par in (0, 1):
    S = RS.setup(par); two, Ah, Rn = S['two'], S['Ah'], S['Rn']
    for row in rows['KP']:
        C = [{s: RS.tofl(cc, S) for s, cc in RS.linear(x).items()} for x in row]
        def val(pt, cv, Dp, Pp):
            return [c_[V[0]] * two + c_[V[1]] * pt[0] + c_[V[2]] * pt[1] + c_[V[3]] * cv * two + c_[V[4]] * Dp[0] + c_[V[5]] * Dp[1] + c_[V[6]] * Pp[0] + c_[V[7]] * Pp[1] + c_[V[8]] * Pp[2] for c_ in C]
        zero = (0 * RS.one, 0 * RS.one); z3 = (0 * RS.one,) * 3
        pts = []
        for vx in S['verts']:
            pts.append(val(vx, 0, zero, z3))
            for cv in (1, -1):
                for s in (1, -1):
                    pts.append(val(vx, cv, (Ah, s * Rn), z3)); pts.append(val(vx, 0, zero, (cv * two, s * Rn, Ah)))
        for s in (1, -1):
            pts.append([c_[V[4]] * Ah + c_[V[5]] * s * Rn for c_ in C]); pts.append([c_[V[7]] * s * Rn + c_[V[8]] * Ah for c_ in C])
        for kt, pt_, kp in pts:
            if not all(RS.nonneg(x) for x in (kp - kt, kp + kt, kp - pt_, kp + pt_)): failb += 1
print('KP failures', failb)
failp = []
for par in (0, 1):
    S = RS.setup(par); two, Ah, Rn, Xh, Dh, Wv = S['two'], S['Ah'], S['Rn'], S['Xh'], S['Dh'], S['W']
    for row in rows['PU']:
        C = [{s: RS.tofl(cc, S) for s, cc in RS.linear(x).items()} for x in row]
        def val(pt, cv, Dp, Pp):
            return [c_[V[0]] * two + c_[V[1]] * pt[0] + c_[V[2]] * pt[1] + c_[V[3]] * cv * two + c_[V[4]] * Dp[0] + c_[V[5]] * Dp[1] + c_[V[6]] * Pp[0] + c_[V[7]] * Pp[1] + c_[V[8]] * Pp[2] for c_ in C]
        zero = (0 * RS.one, 0 * RS.one); z3 = (0 * RS.one,) * 3
        deadzero = all(sp.expand(x.subs({V[3]: 0, V[4]: 0, V[5]: 0, V[6]: 0, V[7]: 0, V[8]: 0})) == 0 for x in row)
        pts = []
        for vx in S['verts']:
            if not deadzero: pts.append(('dead', val(vx, 0, zero, z3)))
            for cv in (1, -1):
                for s in (1, -1):
                    pts.append(('K', val(vx, cv, (Ah, s * Rn), z3))); pts.append(('P', val(vx, 0, zero, (cv * two, s * Rn, Ah))))
        for s in (1, -1):
            pts.append(('ray', [c_[V[4]] * Ah + c_[V[5]] * s * Rn for c_ in C])); pts.append(('ray', [c_[V[7]] * s * Rn + c_[V[8]] * Ah for c_ in C]))
        for kind, (kt, pt_, kp) in pts:
            conds = [Xh * (Wv + 1) * pt_ - Dh * kp, Xh * (Wv + 1) * pt_ + Dh * kp, Xh * pt_ - Dh * kt, Xh * pt_ + Dh * kt, pt_ - (two if kind == 'dead' else 0)]
            if not all(RS.nonneg(x) for x in conds): failp.append((kind, par, row))
print('PU failures', len(failp))
