"""(iii) with a rise: size of the post-rise ratio Y0 against the closed chain: max over sampled l of max(Y0_1, -Y0_1, Y0_2, -Y0_2)
divided by X_j and by n_j (X_{j-1} + 1) + 1 (original path), open and closed prefixes."""
import sys, random, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_l12class as B
from ksp_norise_proof import Xchain
A=M.A; sys.argv=_A
random.seed(int(_A[1])); R={}
for it in range(int(_A[2])):
    T=random.randint(3,6); ns=[random.choice([1,1,2,3,5,10]) for _ in range(T)]; L=T-1
    Wv=M.wclosed([1]+ns)
    for typ in ("open","closed"):
        for j in range(1,L):
            V=M.stack([A.mat(e,ns[0],Wv,1,9) for e in M.START[typ][0]])
            for t in range(1,j): V=M.stack(M.fw(M.MID11,ns[t],Wv,V))
            Ls=np.vstack([V@A.mat(e,ns[j],Wv) for e in B.MID12])
            mx=0
            for l in Ls[np.random.default_rng(it).choice(len(Ls),min(len(Ls),2000),replace=False)]:
                kU,kP=l[0:2],l[3:5]; sc=np.abs(l).max(); rows=[];rhs=[]
                for k,kp in ((kU,l[2]),(kP,l[5])):
                    if np.abs(k).max()>1e-9*sc: rows.append([-k[1],k[0]]); rhs.append(kp)
                if len(rows)==2: Y0=np.linalg.solve(np.array(rows),np.array(rhs)); mx=max(mx,np.abs(Y0).max())
                elif len(rows)==1:
                    u=np.array(rows[0]); mx=max(mx,abs(rhs[0])/np.abs(u).max())
            Xj=Xchain(ns,j); Xm=Xchain(ns,j-1) if j>=1 else 1
            key=(typ,"X_j"); R[key]=max(R.get(key,0),mx/Xj)
            key=(typ,"n_j(X_{j-1}+1)+1"); R[key]=max(R.get(key,0),mx/(ns[j]*(Xm+1)+1))
print(R)
