import sys, os, json
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K, lev2 as L2
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
ST = L2.starts(db, gc); CO = L2.lastcols(db, gc)
SPLIT = {'first-017', 'first-018', 'first-021', 'first-022'}
print(len(ST), len(CO))
from collections import Counter
cnt = Counter(); keys = {}
for s, st in ST.items():
    for g, col in CO.items():
        tf, tU, ql, qk = L2.pair(st, col, s in SPLIT)
        cnt[(len(tU), st['KP'] is not None, any(e != 0 for e in list(ql) + [qk]))] += 1
        keys.setdefault((str(tf), str(tU)), []).append((s, g))
print(cnt, len(keys))
