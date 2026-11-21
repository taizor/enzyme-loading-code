"""Open prefixes at tier t (level 1): support of the U ratio y = (v1, v2)/v0 in 8 directions vs the closed side bounds of
Lemma 158(a) (larger axis side X_t, smaller X_t - 1, diagonals 2 pr(1,t) - 1).  Prints the excess per direction, relative
to eps0 = n0^2/(W-n0+1) * pr(1,t)."""
import sys, random, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M
from ksp_norise_proof import Xchain, pr
A=M.A; sys.argv=_A
random.seed(int(_A[1])); R={}
D=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1)]
for it in range(int(_A[2])):
    T=random.randint(3,6); ns=[random.choice([1,1,2,3,5,10,30,100,300]) for _ in range(T)]; L=T-1
    for npr in (1,2):
        Wv=M.wclosed([npr]+ns)
        V=M.stack([A.mat(e,ns[0],Wv,1,9) for e in M.START["open"][0]])
        for t in range(0,L):
            if t>0: V=M.stack(M.fw(M.MID11,ns[t],Wv,V))
            Vd=V[(V[:,0]>1e-9*np.abs(V).max(1))]
            Y=Vd[:,1:3]/Vd[:,0:1]
            X=Xchain(ns,t); P=pr(ns,1,t) if t>=1 else 1
            e0=ns[0]**2/(Wv-ns[0]+1)*P
            big=(1,0) if t%2==0 else (-1,0)
            for d in D:
                sup=max(Y@np.array(d))
                if d in ((1,0),(-1,0)): bnd=X if d==big else X-1
                elif d in ((0,1),(0,-1)): bnd=X if (d==(0,1))==(t%2==0) else X-1
                else: bnd=2*pr(ns,0,t)-1
                key=(t>0,t%2,d); val=(sup-bnd)/e0
                if val>R.get(key,(-1e9,))[0]: R[key]=(round(val,3),tuple(ns),npr,t,round(sup-bnd,4))
for k in sorted(R): print(k,R[k])
