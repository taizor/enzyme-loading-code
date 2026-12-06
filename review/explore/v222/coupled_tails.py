"""All tails (rise generator x single letter x last generator, from the database) whose U part is one of the 48 coupled
U parts (certificates/u_parts_cert.json.gz 'open'): full 9-vectors, every generation path, K and P rows, mirror classes.
usage: python3 explore/v222/coupled_tails.py OUT.pkl   (from review/)"""
import sys, json, gzip, pickle, time
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
t0 = time.time()
n, W = K.n, K.W
a, b, c = sp.symbols('a b c', positive=True)
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
cert = json.load(gzip.open('certificates/u_parts_cert.json.gz', 'rt'))
openU = {k for k, v in cert.items() if v == 'open'}
SL = K.singles(db)
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
tails = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        vv = (M2.subs(n, b) * colv).applyfunc(sp.expand)
        if all(e == 0 for e in vv):
            continue
        for rr, M in Rs.items():
            t = tuple((M.subs(n, a) * vv).applyfunc(sp.expand))
            ku = '|'.join(str(e) for e in t[0:3])
            if ku in openU:
                tails.setdefault(t, []).append((rr, nm, ci))
print('tails with a coupled U part', len(tails), 'paths', sum(len(v) for v in tails.values()), round(time.time() - t0))
pickle.dump({'tails': tails, 'openU': sorted(openU)}, open(sys.argv[1], 'wb'))
