import sys,json,pickle,sympy as sp; sys.path.insert(0,'lib'); import core_d as K
from collections import Counter
db=K.load_db();gc=json.load(open('certificates/generator_cones.json')); n,W=K.n,K.W
a,b,c=sp.symbols('a b c',positive=True)
SL=K.singles(db); mg=set(gc['types']['mid']['generators'])
gen={nm for nm,v in SL.items() if v[5] in mg}
print('singles',len(SL),'in mid generators',len(gen),sorted(set(SL)-gen))
Rs=dict(K.rises(db,mg)); Cl=dict(K.last_cols(db,set(gc['types']['last']['generators'])))
src={}
for ci,cvv in Cl.items():
    colv=sp.Matrix([sp.expand(e.subs(n,c)) for e in cvv])
    for nm,(g,a_,b_,M1,M2,rid) in SL.items():
        v2=tuple((M2.subs(n,b)*colv).applyfunc(sp.expand))
        if any(e!=0 for e in v2): src.setdefault(v2,set()).add(nm)
Usrc={}
for v2,nms in src.items():
    vv=sp.Matrix(v2)
    for rid,M in Rs.items():
        t=(M.subs(n,a)*vv).applyfunc(sp.expand)
        if any(e!=0 for e in t[0:3]): Usrc.setdefault(tuple(str(e) for e in t[0:3]),set()).update(nms)
onlyng=[k for k,s in Usrc.items() if not (s&gen)]
print('U parts',len(Usrc),'from a generator single letter',len(Usrc)-len(onlyng),'only from non-generators',len(onlyng))
cnt=Counter(frozenset(Usrc[k]) for k in onlyng); print(cnt.most_common(8))
pickle.dump({'gen':sorted(gen),'only_nongen':onlyng},open('/tmp/w/cov2.pkl','wb'))
