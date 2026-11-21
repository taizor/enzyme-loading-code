"""(iii) with a rise at j: after the rise, the class-(i) decoupled survey with the post-rise vector l in place of the start:
U part base + Y.w with Y reachable from the point Y0 of l through tiers j+1..L-1 (exact point support), at W = W*(n', rest).
Reports the worst relative U margin over generators NOT in {20, 21, 24, 25} (full) and over those four (decoupled; they
need the dead support in class (i)).  Sampled left vectors."""
import sys, os, random, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_l12class as B
from ksp_i_dec import gens
from ksp_rise0 import kinds
A=M.A; sys.argv=_A
def hpt(ns,Wv,Y0,U,t0):
    a=U@Y0; b=-U@Y0
    for t in range(t0,len(ns)-1):
        na=np.full(len(U),-np.inf); nb=na.copy()
        for g,aa,bb,*_ in kinds(ns[t],Wv):
            vu=U@np.array([aa,bb]); na=np.maximum(na,(g*a if g>=0 else -g*b)+vu); nb=np.maximum(nb,(g*b if g>=0 else -g*a)-vu)
        a,b=na,nb
    return a
random.seed(int(_A[1])); worst={"full":(9,),"four":(9,)}
for it in range(int(_A[2])):
    T=random.randint(3,6); ns=[random.choice([1,1,2,3,5,10]) for _ in range(T)]; L=T-1
    npr=random.choice([1,2]); Wv=M.wclosed([npr]+ns); G=gens(ns,Wv)
    for j in range(1,L):
        V=M.stack([A.mat(e,ns[0],Wv,1,9) for e in M.START["open"][0]])
        for t in range(1,j): V=M.stack(M.fw(M.MID11,ns[t],Wv,V))
        Ls=np.vstack([V@A.mat(e,ns[j],Wv) for e in B.MID12])
        Ls=Ls[np.random.default_rng(it*7+j).choice(len(Ls),min(len(Ls),400),replace=False)]
        for l in Ls:
            kU,kP=l[0:2],l[3:5]; sc=np.abs(l).max(); rows=[];rhs=[]
            for k,kp in ((kU,l[2]),(kP,l[5])):
                if np.abs(k).max()>1e-9*sc: rows.append([-k[1],k[0]]); rhs.append(kp)
            if not rows: continue
            Y0=np.linalg.lstsq(np.array(rows),np.array(rhs),rcond=None)[0]
            pU=np.array([-kU[1],kU[0]]); pP=np.array([-kP[1],kP[0]])
            for gi,g in enumerate(G):
                base=kU@g[0:2]+kP@g[3:5]; w=g[2]*pU+g[5]*pP
                if not np.any(w): continue
                h=hpt(ns,Wv,Y0,-w[None,:],j+1)[0]; m=(base-h)/max(abs(base),1e-300)
                key="four" if gi in (20,21,24,25) else "full"
                if m<worst[key][0]: worst[key]=(m,gi,tuple(ns),npr,j)
print(worst)
