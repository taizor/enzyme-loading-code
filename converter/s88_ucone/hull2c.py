import json, sympy as sp, numpy as np
from scipy.spatial import ConvexHull
b,c,W=sp.symbols('b c W'); d=json.load(open('ucone.json')); ff=json.load(open('mode.json'))['ff']
Us=[[sp.sympify(t) for t in u] for u in d['U']]; F=sp.lambdify((b,c,W),Us)
keep=[i for i in range(len(Us)) if i not in set(ff)]
rng=np.random.default_rng(0)
S=[(bb,cc,8*bb+5*bb*cc-1+v) for bb in (1,1.5,2,3,6,20) for cc in (1,1.5,2,5,20) for v in (0,0.5,2,10,100)]
union=set()
for s in S:
    X=np.array(F(*s),dtype=float)[keep]
    union|=set(keep[v] for v in ConvexHull(X[:,1:]/X[:,0:1]).vertices)
print('non-FF hull union',len(union),sorted(union))
json.dump({'ffU':ff,'hullNF':sorted(union)},open('hull2.json','w'))
