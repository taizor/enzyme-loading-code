"""(iii) with a rise at tier j: for l = v R_j (v = open single-variable prefix at cut j-1, R_j a two-variable rise letter), test
whether the Lemma-110 ratio Y0 can be chosen in conv H_j (ORIGINAL closed path) and in conv H'_{j+1} (extended path).
Point case (two leads): halfspace test against the hull; line case (one lead): interval test.  Numerical."""
import sys, os, random, numpy as np
from scipy.spatial import ConvexHull
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_l12class as B
A=M.A; sys.argv=_A
def hullpts(ns,t,Wv):
    P=[]
    for e in M.START["closed"][0]:
        r=A.mat(e,ns[0],Wv,1,9)[0]
        if abs(r[0])>0: P.append(r[1:3]/r[0])
    P=np.array(P)
    for s in range(1,t+1):
        Q=[]
        for e in A.MID["C0"]+A.MID["C1"]+A.MID["FC"]+A.MID["X"]:
            m=A.mat(e,ns[s],Wv); Q.append(m[1,1]/m[0,0]*P+np.array([m[0,1],m[0,2]])/m[0,0])
        P=np.vstack(Q); P=P[ConvexHull(P).vertices]
    return P
def test(l,P,eq):
    kU,kP=l[0:2],l[3:5]; sc=np.abs(l).max(); rows=[]
    for k,kp in ((kU,l[2]),(kP,l[5])):
        if np.abs(k).max()>1e-9*sc: rows.append((np.array([-k[1],k[0]]),kp))
    if not rows: return None
    if len(rows)==1:
        u,kp=rows[0]; v=P@u; tol=1e-9*(np.abs(v).max()+abs(kp)); return v.min()-tol<=kp<=v.max()+tol
    Y=np.linalg.solve(np.array([rows[0][0],rows[1][0]]),np.array([rows[0][1],rows[1][1]]))
    return bool(np.all(eq[:,:2]@Y+eq[:,2]<=1e-9*(1+np.abs(Y).max())*np.abs(eq[:,:2]).sum(1)))
random.seed(int(_A[1])); st={"orig":[0,0],"ext":[0,0]}; ex=[]
for it in range(int(_A[2])):
    T=random.randint(3,5); ns=[random.choice([1,1,2,3]) for _ in range(T)]; L=T-1
    npr=random.choice([1,2]); Wv=M.wclosed([npr]+ns)
    for j in range(1,L):
        V=M.stack([A.mat(e,ns[0],Wv,1,9) for e in M.START["open"][0]])
        for t in range(1,j): V=M.stack(M.fw(M.MID11,ns[t],Wv,V))
        H={"orig":hullpts(ns,j,Wv),"ext":hullpts([npr]+ns,j+1,Wv)}
        EQ={k:ConvexHull(P).equations for k,P in H.items()}
        Ls=np.vstack([V@A.mat(e,ns[j],Wv) for e in B.MID12]); Ls=Ls[np.random.default_rng(it).choice(len(Ls),min(len(Ls),3000),replace=False)]
        for l in Ls:
            for k in H:
                r=test(l,H[k],EQ[k])
                if r is None: continue
                st[k][0]+=1; st[k][1]+=int(r)
                if not r and k=="ext" and len(ex)<4: ex.append((ns,npr,j,np.round(l,2)))
print({k:f"{v[1]}/{v[0]} inside" for k,v in st.items()}); print(ex)
