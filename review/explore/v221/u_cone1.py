import pickle, sympy as sp, sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib')); import core_d as K
T=pickle.load(open('/tmp/w/rise2_tails.pkl','rb'))
U={t[0:3] for t in T if any(e!=0 for e in t[0:3])}
still=pickle.load(open('/tmp/w/u_still2.pkl','rb')); S=set(still)
proven=[u for u in U if u not in S]
a,b,c=sp.symbols('a b c',positive=True); W=K.W
def key(u):
    v=[sp.expand(x) for x in u[1:3]]
    if v[0]==0 and v[1]==0: return ('zero',)
    # normalize by content: divide by gcd of all coefficients and sign of a leading term
    g=sp.gcd_terms(sp.gcd(v[0],v[1])) if True else 1
    P=[sp.Poly(x,a,b,c,W) for x in v]
    cont=sp.gcd([co for p in P for co in p.coeffs()])
    vv=tuple(sp.expand(x/cont) for x in v)
    return vv
D={}
for u in proven: D.setdefault(key(u),[]).append(u)
hit=0; nz=0
for v in still:
    k=key(v)
    if k==('zero',): nz+=1; continue
    if k in D: hit+=1
print('still',len(still),'zero s_U',nz,'same direction as a proven part (constant multiple)',hit)
