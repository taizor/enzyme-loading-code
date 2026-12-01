"""(iii): letters 130 and 174: find ONE triangle of H'_1 points containing both (1, -n0) and (3/2)(1, -n0) (mirror for 174)
for all n' >= 1, n0 >= 1 (symbolic weights, coefficient test).  Then y0 = (1+eps)(1, -n0), eps <= 1/2, lies in it."""
from prefix_loader import prefix_src
import sys
sys.path.insert(0,".")
exec(prefix_src("ksp_iii_inclsym.py", "bad=[]"))
import numpy as np
def tri_ok(sub,targets):
    pts=[H1[i] for i in sub]; lam=sp.symbols("l0:3")
    for y in targets:
        eqs=[sum(lam[i]*pts[i][0] for i in range(3))-y[0],sum(lam[i]*pts[i][1] for i in range(3))-y[1],sum(lam)-1]
        sol=sp.solve(eqs,lam,dict=True)
        if not sol or len(sol[0])<3 or not all(nn(sol[0][l]) for l in lam): return False
    return True
smps=[{a:0,b:0},{a:0,b:3},{a:3,b:0},{a:3,b:3},{a:20,b:0},{a:20,b:20},{a:1,b:0},{a:0,b:1},{a:7,b:2}]
for mirror in (False,True):
    T=[(sp.Integer(1),-(1+a)),(sp.Rational(3,2),-sp.Rational(3,2)*(1+a))]
    if mirror: T=[(y2,y1) for y1,y2 in T]
    Pn=[np.array([[float(x.subs(sm)) for x in p] for p in H1]) for sm in smps]
    Tn=[[np.array([float(x.subs(sm)) for x in y]) for y in T] for sm in smps]
    def numok(sub):
        for k in range(len(smps)):
            Q=Pn[k][list(sub)]; Aeq=np.vstack([Q.T,np.ones(3)])
            if abs(np.linalg.det(Aeq))<1e-9: return False
            for yn in Tn[k]:
                lam=np.linalg.solve(Aeq,np.r_[yn,1])
                if lam.min()<-1e-9: return False
        return True
    d=np.linalg.norm(Pn[0]-Tn[0][1],axis=1); cand=list(np.argsort(d)[:40])
    found=None
    for sub in itertools.combinations(cand,3):
        if numok(sub) and tri_ok(sub,T): found=[H1[i] for i in sub]; break
    print("mirror" if mirror else "letter 130", "triangle:",found)
