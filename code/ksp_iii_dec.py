"""(iii) open start, two-variable first letter, NO rise: decoupled survey at W = F * W*(1, n0..nL) (Proposition 151).
U part: t_f - h(-t_U) with h the exact support of the U ratios reachable from the open start points (all 2-variable open
first letters) through tiers 1..L-1;  crude version: h <= X_{L-1} |u|_1 (X of the ORIGINAL path).  K/P parts: box e >= 1."""
import sys, os, random, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M
A=M.A; sys.argv=_A
from ksp_norise_proof import Xchain
def pts(n0,Wv):
    P=[]
    for e in M.START["open"][0]:
        v=A.mat(e,n0,Wv,1,9)[0]
        if abs(v[0])>0: P.append(v[1:3]/v[0])
    return np.array(P)
def hsup(ns,Wv,U):
    P=pts(ns[0],Wv); a=(U@P.T).max(1); b=(-U@P.T).max(1)
    for t in range(1,len(ns)-1):
        na=np.full(len(U),-np.inf); nb=na.copy()
        for e in M.MID11:
            m=A.mat(e,ns[t],Wv); g,aa,bb=m[1,1]/m[0,0],m[0,1]/m[0,0],m[0,2]/m[0,0]
            vu=U@np.array([aa,bb]); na=np.maximum(na,(g*a if g>=0 else -g*b)+vu); nb=np.maximum(nb,(g*b if g>=0 else -g*a)-vu)
        a,b=na,nb
    return a
random.seed(int(_A[1])); worst=(9,); worstc=(9,)
sizes=[(1,1,1,1),(1,1,1,1,1),(1,2,1,1,30),(1,1,1,30),(1,10,10,30),(10,2,3,1,10,100)]
for _ in range(int(_A[2])):
    T=random.randint(3,9); sizes.append(tuple(random.choice([1,1,1,2,3,5,10,30,100]) for _ in range(T)))
for ns in sizes:
    ns=list(ns); L=len(ns)-1; Wv=M.wclosed([1]+ns)*float(os.environ.get("F","1")); X=Xchain(ns,L-1)
    for k,ents in enumerate(A.GENF):
        t=np.zeros(9)
        for j,f in ents: t[j]=f(ns[L],Wv)
        if not np.any(t[1:3]): continue
        h=hsup(ns,Wv,-t[1:3][None,:])[0]; m=(t[0]-h)/abs(t[0]); mc=(t[0]-X*np.abs(t[1:3]).sum())/abs(t[0])
        if m<worst[0]: worst=(m,k,tuple(ns))
        if mc<worstc[0]: worstc=(mc,k,tuple(ns))
print("exact open-start support, worst decoupled U margin:",worst); print("crude X|u|_1:",worstc)
# side-free bound: mixed (p,q): X max + Z min (+ max, for safety at t=0 overshoot); same-sign: X M
def Zchain(ns,t):
    X,Z=ns[0]+1,ns[0]
    for s in range(1,t+1):
        n=ns[s]; X,Z=(n+1)*X+(n if s%2 else 0),(n+1)*Z+(0 if s%2 else n)
    return Z
random.seed(int(_A[1])); w2=(9,)
for ns in sizes:
    ns=list(ns); L=len(ns)-1; Wv=M.wclosed([1]+ns); X=Xchain(ns,L-1); Zc=Zchain(ns,L-1)
    for k,ents in enumerate(A.GENF):
        t=np.zeros(9)
        for j,f in ents: t[j]=f(ns[L],Wv)
        if not np.any(t[1:3]): continue
        u=-t[1:3]
        if u[0]*u[1]>=0: b=X*np.abs(u).max()
        else: b=X*np.abs(u).max()+(Zc+1)*np.abs(u).min()
        m=(t[0]-b)/abs(t[0])
        if m<w2[0]: w2=(m,k,tuple(ns))
print("side-free bound:",w2)
