"""Class (i) decoupled survey.  For each closed level-2 start v0 (23) and last generator G (33):
 U-type part:  base + Y.w,  base = kU.G_KU[:2] + kP.G_PU[:2],  w = G_KU[2] perp(kU) + G_PU[2] perp(kP),
 Y in the set reachable from Y0 (Lemma 110) by the 24 single-variable level-2 maps on tiers 1..L-1 (exact support recursion).
 KP part ignored here.  Prints, per size, the worst relative margin (base - h(-w))/|base| and its (start, gen).
Usage: ksp_i_dec.py n0,..,nL [...]  (env F)"""
import sys, os, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M
from ksp_rise0 import kinds
A,B=M.A,M.B
sys.argv=_A
def Y0of(v0):
    kU,kP=v0[0:2],v0[3:5]; rows=[];rhs=[]
    for k,kp in ((kU,v0[2]),(kP,v0[5])):
        if np.any(k): rows.append([-k[1],k[0]]); rhs.append(kp)
    if not rows: return None,None
    Y=np.linalg.lstsq(np.array(rows),np.array(rhs),rcond=None)[0]
    return Y, np.array(rows)
def hpt(ns,Wv,Y0,U):
    """exact support h_{L-1}(u) and h(-u) of the set reachable from the point Y0, tiers 1..L-1"""
    a=U@Y0; b=-U@Y0
    for t in range(1,len(ns)-1):
        na=np.full(len(U),-np.inf); nb=np.full(len(U),-np.inf)
        for g,aa,bb,*_ in kinds(ns[t],Wv):
            vu=U@np.array([aa,bb])
            na=np.maximum(na,(g*a if g>=0 else -g*b)+vu); nb=np.maximum(nb,(g*b if g>=0 else -g*a)-vu)
        a,b=na,nb
    return a,b
def gens(ns,Wv):
    L=len(ns)-1; out=[]
    for ents in B.GEN2F:
        v=np.zeros(9)
        for j,f in ents: v[j]=f(ns[L],Wv)
        out.append(v)
    return out
def survey(ns,Wv):
    res=[]
    starts=[A.mat(e,ns[0],Wv,1,9)[0] for e in M.START["closed"][1]]
    G=gens(ns,Wv)
    for si,v0 in enumerate(starts):
        Y0,_=Y0of(v0)
        kU,kP=v0[0:2],v0[3:5]; pU=np.array([-kU[1],kU[0]]); pP=np.array([-kP[1],kP[0]])
        for gi,g in enumerate(G):
            base=kU@g[0:2]+kP@g[3:5]; w=g[2]*pU+g[5]*pP
            if not np.any(w) and base==0: continue
            if np.any(w):
                hm=hpt(ns,Wv,Y0,-w[None,:])[0][0]
            else: hm=0.0
            res.append(((base-hm)/max(abs(base),1e-300),si,gi))
    res.sort(); return res
if __name__=="__main__":
    for s in _A[1:]:
        ns=[int(x) for x in s.split(",")]; Wv=M.wclosed(ns)*float(os.environ.get("F","1"))
        r=survey(ns,Wv); print(ns,f"W={Wv:.1f}",[(round(m,4),si,gi) for m,si,gi in r[:5]],flush=True)
