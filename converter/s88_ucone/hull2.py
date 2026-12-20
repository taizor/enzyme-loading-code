import json, sympy as sp, numpy as np
from scipy.spatial import ConvexHull
b,c,W=sp.symbols('b c W'); d=json.load(open('ucone.json')); ffp=set(map(tuple,json.load(open('ffpairs.json'))))
ffU=[i for i,ps in enumerate(d['pairs']) if any(tuple(p) in ffp for p in ps)]
print('FF U parts',len(ffU), 'FF among 14 hull', sorted(set(ffU)&set(d['hull'])))
Us=[[sp.sympify(t) for t in u] for u in d['U']]; F=sp.lambdify((b,c,W),Us)
keep=[i for i in range(len(Us)) if i not in set(ffU)]
S=[(bb,cc,WW) for bb in (1,2,3,6) for cc in (1,2,5) for WW in (4*bb*cc+3, 20*bb*cc, 200*bb*cc)]
union=set()
for s in S:
    X=np.array(F(*s),dtype=float)[keep]
    union|=set(keep[v] for v in ConvexHull(X[:,1:]/X[:,0:1]).vertices)
print('non-FF hull union',len(union),sorted(union))
json.dump({'ffU':ffU,'hullNF':sorted(union)},open('hull2.json','w'))
