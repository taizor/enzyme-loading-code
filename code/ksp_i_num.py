"""Class (i) numerical checks: (1) the crude Bellman chain (tau >= 1 for KP-alive starts, tau >= 0 otherwise; mixed small
negative part added as X|m|) dominates the exact point-start dead support for the 56 dead pairs; (2) the exact class-(i)
minimum (all two-variable first letters x right vectors from level-2 generators) is >= 0 at W*."""
import sys, os, random, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_l12class as B
from ksp_i_dec import gens, Y0of
from ksp_i_dead import hD as hDpt
from ksp_norise_proof import chainAB, Xchain
A=M.A; sys.argv=_A
random.seed(int(_A[1])); NS=int(_A[2]); viol=0; tot=0; worst=np.inf
for it in range(NS):
    T=random.randint(4,int(os.environ.get("TM","6"))); ns=[random.choice([1,1,1,2,3,5,10,30]) for _ in range(T)]; L=T-1
    Wv=M.wclosed(ns); X=Xchain(ns,L-1)
    starts=[A.mat(e,ns[0],Wv,1,9)[0] for e in M.START["closed"][1]]; G=gens(ns,Wv)
    for si,v0 in enumerate(starts):
        Y0=Y0of(v0)[0]
        if Y0 is None: continue
        kU,kP=v0[0:2],v0[3:5]; pU=np.array([-kU[1],kU[0]]); pP=np.array([-kP[1],kP[0]]); kp=np.any(v0[6:9])
        for gi in (20,21,24,25):
            g=G[gi]; w=g[2]*pU+g[5]*pP
            if not np.any(w): continue
            hd=hDpt(ns,Wv,Y0,-w[None,:],kp)[1][0]
            if not np.isfinite(hd): continue
            Mx,mx=max(abs(w[0]),abs(w[1])),min(abs(w[0]),abs(w[1]))
            mixed=w[0]*w[1]<0
            ub=max(float(chainAB(ns,t)[0])*Mx-(0 if mixed else float(chainAB(ns,t)[2])*mx)+(X*mx if mixed else 0) for t in range(1 if kp else 0,L))
            tot+=1
            if hd>ub*(1+1e-12)+1e-9: viol+=1
    # exact class minimum
    cols=np.zeros((len(B.GEN2F),9))
    for k,ents in enumerate(B.GEN2F):
        for j,f in ents: cols[k,j]=f(ns[L],Wv)
    R=cols
    for t in range(L-1,0,-1): R=B.dedup(np.vstack([(A.mat(e,ns[t],Wv)@R.T).T for e in B.MID22]))
    V=np.array([A.mat(e,ns[0],Wv,1,9)[0] for e in B.FIRST2])
    P=V@R.T; Q=np.abs(V)@np.abs(R).T; Q[Q==0]=1; worst=min(worst,(P/Q).min())
print(f"crude dead chain >= exact point-start h^D: {viol} violations in {tot} cases; exact class (i) min/scale at W*: {worst:.3e}")
