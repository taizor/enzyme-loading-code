import sys, time, pickle, random; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, numpy as np, core_d as K
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csc_matrix
t0=time.time()
T=pickle.load(open('/tmp/w/rise2_tails.pkl','rb'))
U=sorted({t[0:3] for t in T if any(e!=0 for e in t[0:3])},key=str)
still=set(pickle.load(open('/tmp/w/u_still2.pkl','rb')))
proven=[u for u in U if u not in still]; targets=[u for u in U if u in still]
a,b,c=sp.symbols('a b c',positive=True); W=K.W
rnd=random.Random(5)
pts=[]
for _ in range(12):
    av,bv,cv=rnd.choice([1,1,2,3,5]),rnd.choice([1,1,2,3,5]),rnd.choice([1,1,2,3,5]); n0=rnd.choice([1,2]); S0=rnd.choice([0,0,1,3]); S1=rnd.choice([0,1,3])
    Pp=(n0+1)*(1+S0+S1); Wv=bv*((av+1)*Pp*(cv+2)+cv*((av+1)*S0+1))-1+rnd.choice([0,0,5,50])
    pts.append((av,bv,cv,Wv))
def suvec(u):
    d={}
    for i in (1,2):
        for mon,co in sp.Poly(sp.expand(u[i]),a,b,c,W).terms(): d[(i,)+mon]=int(co)
    return d
fsf=[sp.lambdify((a,b,c,W),u[0]) for u in proven]
PU=[suvec(u) for u in proven]
PV=np.array([[f(*p) for p in pts] for f in fsf],float)
print('vectors',round(time.time()-t0),flush=True)
res={}
for k,v in enumerate(targets):
    tu=suvec(v); keys=set(tu)
    cols=[i for i,pu in enumerate(PU) if pu and set(pu)<=keys]
    if not cols: res[k]=None; continue
    uk=sorted(keys); ui={kk:r for r,kk in enumerate(uk)}
    Aeq=lil_matrix((len(uk),len(cols)))
    for j,i in enumerate(cols):
        for kk,co in PU[i].items(): Aeq[ui[kk],j]=co
    beq=np.array([tu[kk] for kk in uk],float)
    tv=np.array([float(sp.sympify(v[0]).subs({a:p[0],b:p[1],c:p[2],W:p[3]})) for p in pts])
    obj=(PV[cols]/np.abs(tv)).sum(axis=1)
    sol=linprog(obj,A_eq=csc_matrix(Aeq),b_eq=beq,bounds=(0,None),method='highs')
    if sol.status==0:
        sup=[(cols[j],x) for j,x in enumerate(sol.x) if x>1e-9]
        slack=tv-sum(x*PV[i] for i,x in sup)
        res[k]=(sup,slack.min())
    else: res[k]=False
    if k%40==0: print(k,round(time.time()-t0),flush=True)
pickle.dump((targets,proven,res),open('/tmp/w/u_lp2_res.pkl','wb'))
from collections import Counter
print(Counter('none' if r is None else 'infeasible' if r is False else ('slack>=0' if r[1]>=-1e-6 else 'slack<0') for r in res.values()))
