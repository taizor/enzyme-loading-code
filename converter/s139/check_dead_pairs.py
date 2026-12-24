#!/usr/bin/env python3
"""Phase 37 (exploration, not a premise of the Lean proofs): the data of the dead special pairs of Proposition S139.

For the special last generators 175, 181 (measured row PU) and 247, 255 (measured row KU) and every start, prints the
form of the dead value (sign of the second component, shift flag = other lead zero) and whether the cores of
`dead_val_*` (EnzymeLoadingLean/S139DeadVal.lean) have nonnegative coefficients after c = 1 + c', n0 = 1 + n',
W = 2(c + 2)(n0 + 1) + c - 1 + w.  Usage: python3 check_dead_pairs.py <v2.31 review directory>
"""
import sys, os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gen_s139c1.py')).read()
pre = src.split("# ---- Dom(n0")[0].replace("REV, LD = sys.argv[1:3]", "REV = sys.argv[1]")
exec(pre)
ww = sp.Symbol('w')
def chk(e):
    e = sp.expand(sp.sympify(e).subs({c: 1 + c, n0: 1 + n0}, simultaneous=True).subs(W, 2 * (1 + c + 2) * (1 + n0 + 1) + (1 + c) - 1 + ww))
    return e == 0 or all(co >= 0 for co in sp.Poly(e, c, n0, ww).coeffs())
x = (c + 1) * (W + 2) - 1; z = W + 1
def core(V, L, k, G, br): return x * V - (c + 1) * (L + k) * z ** 2 + (c + 1) * G * br
def brP(L, k, th, sh): return n0 * ((L + k) * z - th * k * x) - sh * x * k
allok = True
for lk in SPECIAL:
    q = col[lk]
    meas = 'PU' if q[0] == 0 and q[1] == 0 and q[2] == 0 else 'KU'
    for i in STARTS:
        r = row[i]
        if meas == 'PU': L, s_, oth, V, qkp = r[4], r[3], (r[0], r[1]), q[3] * r[3] + q[4] * r[4], q[5]
        else: L, s_, oth, V, qkp = r[0], r[1], (r[3], r[4]), q[0] * r[0] + q[1] * r[1], q[2]
        if L == 0 and s_ == 0: print(lk, i, 'measured row zero'); continue
        sh = 0 if oth != (0, 0) else 1
        if chk(s_):
            ok = chk(brP(L, s_, 1, sh)) and chk(core(V, L, s_, 4, brP(L, s_, 1, sh))) and chk(core(V, L, s_, 2, brP(L, s_, 0, sh)))
            sg = '+'
        else:
            k = -s_; ok = chk(k) and chk(brP(L, k, 0, sh)) and chk(core(V, L, k, 2, brP(L, k, 0, sh))); sg = '-'
        allok &= ok
        print(lk, i, meas, 'second', sg, 'shift', sh, 'q_kp', sp.factor(qkp), 'cores', 'OK' if ok else 'FAIL')
print('ALL OK' if allok else 'SOME FAIL')
