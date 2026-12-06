"""The U parts of the S88 class that fail (C1) on the base domain: subdomain splits, then exact witnesses F < 0 (h_{L-2} by
the recursion of Lemma S64, W rounded up above every Theorem 25 root). usage: python3 explore/v223/s88_open.py PROBE.pkl OUT.pkl"""
import sys, pickle, random, math, time
sys.path.insert(0, 'lib'); sys.path.insert(0, 'explore/v223'); sys.path.insert(0, 'explore/v221')
import sympy as sp, uparts as U, deadparts as D, domains, h1
from u_cert import lp
from fractions import Fraction as Fr
src = open('explore/v223/s88_probe.py').read()
exec(src[src.index('def lvl2'):src.index('Up = {}; KP = {}')])
import core_d as K
db = K.load_db(); n = K.n
H0 = []
for r in db['types']['first']:
    E = K.s53(r); v = [sp.expand(E.get(('001001', c_), 0)) for c_ in K.L1]
    if v[0] == 1: H0.append((sp.lambdify(n, v[1]), sp.lambdify(n, v[2])))
def h_exact(ns, d):
    p = max(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1] for y1, y2 in H0)
    q = max(-(Fr(y1(ns[0])) * d[0] + Fr(y2(ns[0])) * d[1]) for y1, y2 in H0)
    for nn in ns[1:]:
        mp = max((nn + (1 if d[j] > 0 else 0)) * d[j] for j in (0, 1)); mq = max((nn + (1 if -d[j] > 0 else 0)) * (-d[j]) for j in (0, 1))
        p, q = max(nn * p + mp, (nn + 1) * q - nn * min(d)), max(nn * q + mq, (nn + 1) * p + nn * max(d))
    return p
def zstar(ns):
    be, de = h1.Path([('t', x - 1) for x in ns]).forms()['L']
    fms = list(domains.rule(ns)) + [(int(be), int(de))]
    r = max((B + math.sqrt(B * B + 4 * (B - D))) / 2 for B, D in fms)
    return Fr(math.ceil(r * 10 ** 6), 10 ** 6)
pr = pickle.load(open(sys.argv[1], 'rb'))
a, b, c, W = U.a, U.b, U.c, K.W
t0 = time.time(); out = {}
for u in pr['badU']:
    ok = all(c1(u, fa, fb, fc) for nm, fa, fb, fc in U.subdomains()[1:])
    wit = None
    if not ok:
        rnd = random.Random(3)
        for _ in range(600):
            L = rnd.randint(3, 9); ns = [rnd.choice([1, 1, 2, 3]) for _ in range(L - 1)] + [rnd.choice([1, 1, 2, 3, 4]) for _ in range(2)]
            z = zstar(ns); Wr = sp.Rational((z - 1).numerator, (z - 1).denominator)
            sf, s1, s2 = (Fr(str(sp.expand(x.subs({b: ns[L - 1], c: ns[L], W: Wr})))) for x in u)
            Fv = sf - h_exact(ns[:L - 1], (-s1, -s2))
            if Fv < 0: wit = (ns, z - 1, Fv); break
    out[u] = ('split' if ok else ('coupled' if wit else 'open'), wit)
    print(out[u][0], round(time.time() - t0), flush=True)
pickle.dump(out, open(sys.argv[2], 'wb'))
from collections import Counter; print(Counter(v[0] for v in out.values()))
