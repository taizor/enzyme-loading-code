import sys, time; sys.path.insert(0,'lib')
import core_d as K, sympy as sp
t0=time.time()
db=K.load_db(); n,W=K.n,K.W
a,b,c=sp.symbols('a b c',positive=True)
S=K.singles(db)
import json; gc=json.load(open('certificates/generator_cones.json')); R=K.rises(db,set(gc['types']['mid']['generators']))
Cl=K.last_cols(db,set(gc['types']['last']['generators'])); print(len(R),len(Cl))
V2={}
for ci,cv in Cl:
    cvec=sp.Matrix([sp.expand(e.subs(n,c)) for e in cv])
    for nm,(g,aa,bb,M1,M2,rid) in S.items():
        v2=tuple((M2.subs(n,b)*cvec).applyfunc(sp.expand))
        if any(e!=0 for e in v2): V2.setdefault(v2,[]).append((ci,nm))
print('v2 distinct',len(V2),time.time()-t0,flush=True)
T={}
Rs=[(rid,M.subs(n,a)) for rid,M in R]
for v2,src in V2.items():
    vv=sp.Matrix(v2)
    for rid,M in Rs:
        t=tuple((M*vv).applyfunc(sp.expand))
        if any(e!=0 for e in t): T.setdefault(t,[]).append((rid,src[0]))
print('tails distinct',len(T),time.time()-t0,flush=True)
import pickle; pickle.dump(T,open('/tmp/w/rise2_tails.pkl','wb'))
kp=set()
for t in T:
    kp.add(('K',t[3:6])); kp.add(('P',t[6:9]))
kp={x for x in kp if any(e!=0 for e in x[1])}
print('K/P rows distinct',len(kp), 'U parts distinct', len({t[0:3] for t in T}))
