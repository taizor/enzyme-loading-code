"""Class (i): dead words (KP row zero at the cut L-1).  Dead set D_t = X_t(H_t-1) u C0_t(D_t-1), D_0 = {Y0} if the start has
no KP row, else empty; H_t = all words from Y0.  Prints the worst (base - h^D(-w))/|base| over starts x generators.
Usage: ksp_i_dead.py n0,..,nL [...] (env F)"""
import sys, os, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M
from ksp_rise0 import kinds
from ksp_i_dec import Y0of, gens
A,B=M.A,M.B
sys.argv=_A
def hD(ns,Wv,Y0,U,startKP):
    a=U@Y0; b=-U@Y0                                   # full
    if startKP: da=np.full(len(U),-np.inf); db=da.copy()
    else: da,db=a.copy(),b.copy()
    for t in range(1,len(ns)-1):
        na=np.full(len(U),-np.inf); nb=na.copy(); nda=na.copy(); ndb=na.copy()
        for g,aa,bb,c0,fc,c1,m in kinds(ns[t],Wv):
            vu=U@np.array([aa,bb])
            ta=(g*a if g>=0 else -g*b)+vu; tb=(g*b if g>=0 else -g*a)-vu
            na=np.maximum(na,ta); nb=np.maximum(nb,tb)
            if c0:
                fin=np.isfinite(da)
                if fin.any():
                    xa=np.where(fin,(g*np.where(fin,da,0) if g>=0 else -g*np.where(fin,db,0))+vu,-np.inf)
                    xb=np.where(fin,(g*np.where(fin,db,0) if g>=0 else -g*np.where(fin,da,0))-vu,-np.inf)
                    nda=np.maximum(nda,xa); ndb=np.maximum(ndb,xb)
            elif not (fc or c1):                       # X
                nda=np.maximum(nda,ta); ndb=np.maximum(ndb,tb)
        a,b,da,db=na,nb,nda,ndb
    return a,da
def survey(ns,Wv):
    res=[]
    starts=[A.mat(e,ns[0],Wv,1,9)[0] for e in M.START["closed"][1]]
    for si,v0 in enumerate(starts):
        Y0,_=Y0of(v0); kU,kP=v0[0:2],v0[3:5]; pU=np.array([-kU[1],kU[0]]); pP=np.array([-kP[1],kP[0]])
        if Y0 is None: continue
        for gi,g in enumerate(gens(ns,Wv)):
            base=kU@g[0:2]+kP@g[3:5]; w=g[2]*pU+g[5]*pP
            if not np.any(w): continue
            h,hd=hD(ns,Wv,Y0,-w[None,:],np.any(v0[6:9]))
            if np.isfinite(hd[0]): res.append(((base-hd[0])/max(abs(base),1e-300),si,gi,"dead"))
            res.append(((base-h[0])/max(abs(base),1e-300),si,gi,"full"))
    return res
if __name__=="__main__":
    for s in _A[1:]:
        ns=[int(x) for x in s.split(",")]; Wv=M.wclosed(ns)*float(os.environ.get("F","1"))
        r=sorted(x for x in survey(ns,Wv) if x[3]=="dead")
        print(ns,f"W={Wv:.1f} dead:",[(round(m,4),si,gi) for m,si,gi,_ in r[:4]],flush=True)
