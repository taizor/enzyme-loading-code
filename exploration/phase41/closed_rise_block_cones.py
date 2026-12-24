# Exploration only (floating point, not a proof): block cones for closed words that rise at 1 <= j <= L-3.
# Level 1: U with the leads D1, Q2; K; P.  Level 2: KU with the KP lead q; PU with q; KP.
# Prints the least relative value of the last letters at W* and the least W / W* for which all values are >= 0.
import re,sys,os,numpy as np
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
src=open(ROOT+'/EnzymeLoadingLean/TierDBData.lean').read()
fast=open(ROOT+'/EnzymeLoadingLean/S88Fast.lean').read()
i=fast.index('def decodeTerm'); print(fast[i:i+300]) if len(sys.argv)>1 else None
def lst(name):
    a=src.index('def '+name+' '); a=src.index(':=',a)+2
    b=src.find('\ndef ',a); b=len(src) if b<0 else b
    t=src[a:b]; t=t[:t.rindex(']')+1]
    return eval(re.sub(r'--.*','',t))
F,M,L=lst('firstL'),lst('midL'),lst('lastL')
def ev(l,n,W):
    s=0.
    for c in l:
        r=c>>56; m=r>>1
        if r&1: m=-m
        s+=m*float(n)**(c&255)*float(W)**((c>>8)&255)
    return s
def mat(E,n,W):
    A=np.zeros((20,20))
    for x,y,l in E: A[x,y]+=ev(l,n,W)
    return A
import math, random, itertools
# letter maps (g, a, b) as functions of n: letterData fields (gc, gn, ac, an, bc, bn)
LD=[(-1,0,0,0,0,0),(-1,0,0,-1,0,1),(-1,1,0,0,0,1),(-1,0,0,1,0,-1),(-1,0,0,0,0,0),(-1,1,0,1,0,0),(-1,-1,0,0,0,-1),(-1,-1,0,-1,0,0),(-1,0,0,0,0,0),
(0,0,1,0,0,0),(0,0,1,-1,0,1),(0,1,1,0,0,1),(0,0,1,1,0,-1),(0,0,1,0,0,0),(0,1,1,1,0,0),(0,-1,1,0,0,-1),(0,-1,1,-1,0,0),(0,0,1,0,0,0),
(0,0,0,0,1,0),(0,0,0,-1,1,1),(0,1,0,0,1,1),(0,0,0,1,1,-1),(0,0,0,0,1,0),(0,1,0,1,1,0),(0,-1,0,0,1,-1),(0,-1,0,-1,1,0),(0,0,0,0,1,0),
(0,0,0,0,0,0),(0,0,0,-1,0,1),(0,1,0,0,0,1),(0,0,0,1,0,-1),(0,0,0,0,0,0),(0,1,0,1,0,0),(0,-1,0,0,0,-1),(0,-1,0,-1,0,0),(0,0,0,0,0,0),(0,0,0,0,0,0)]
CARR=list(range(0,9)); C1=list(range(9,18)); FC=list(range(18,27)); XK=list(range(27,37))
def gab(i,n):
    gc,gn,ac,an,bc,bn=LD[i]; return gc+gn*n, ac+an*n, bc+bn*n
def prI(n,a,b):
    r=1
    for u in range(a,b): r*=n[u]+1
    return r
def dseq(n,L):
    d=[0]
    for i in range(L+2): d.append((n[i]+1)*d[i]+(-1)**i)
    return d
def wstar_odd(n,L):
    d=dseq(n,L); Pi=lambda i: prI(n,0,i); c=lambda i: Pi(i)-d[i]
    P=lambda k: prI(n,k,L+1); M=lambda i: prI(n,i+1,L)
    forms=[]
    for i in range(L):
        beta=n[i]*(c(i)*M(i)*(n[L]+2)+2*d[i]*P(i+1))+sum(n[j]*(P(j+1) if j%2==(L-1)%2 else M(j)) for j in range(i+1,L))
        delta=(2*n[i]*Pi(i)+1)*M(i)-1; forms.append((beta,delta))
    eL=sum(n[j]*prI(n,j+1,L) for j in range(L) if j%2==1)
    gL=sum(n[j]*prI(n,j+1,L-1) for j in range(L-1) if j%2==0)
    bl=n[0]*P(1)+n[L]*(2*eL+1)+sum(n[j]*P(j+1) for j in range(2,L-1) if j%2==0)
    dl=(n[L-1]+1)*gL; forms.append((bl,dl))
    W=0
    for b,dd in forms:
        D=b*b+4*b-4*dd
        z=(b+math.sqrt(D))/2 if D>=0 else 0
        W=max(W,z-1)
    return W
def uniq(R):
    R=R[np.abs(R).max(1)>0]
    return np.unique(np.round(R,6),axis=0)
A1=range(1,10);A2=range(10,19)
def lev(E,xs,ys): return any(e[0] in xs and e[1] in ys for e in E)
M11=[E for E in M if lev(E,A1,A1)];M12=[E for E in M if lev(E,A1,A2)];M22=[E for E in M if lev(E,A2,A2)]
F1=[E for E in F if lev(E,[1],A1)]; L2=[E for E in L if lev(E,A2,[19])]
def classmin(ns,j,W):
    L_=len(ns)-1
    l=np.array([mat(E,ns[0],W)[1,1:10] for E in F1])
    for s in range(1,j):
        l=uniq(np.vstack([l@mat(E,ns[s],W)[1:10,1:10] for E in M11]))
    l=uniq(np.vstack([l@mat(E,ns[j],W)[1:10,10:19] for E in M12]))
    r=np.array([mat(E,ns[L_],W)[10:19,19] for E in L2])
    for s in range(L_-1,j,-1):
        r=uniq(np.vstack([r@mat(E,ns[s],W)[10:19,10:19].T for E in M22]))
    best=1e300
    for a in range(0,len(l),2000):
        V=l[a:a+2000]@r.T; Ab=np.abs(l[a:a+2000])@np.abs(r).T
        ok=Ab>0; best=min(best,(V[ok]/Ab[ok]).min())
    return best,len(l),len(r)
import math
from scipy.spatial import ConvexHull
def ep(s): return s
def wstar(n):
    L=len(n)-1
    if L%2==0: return wstar_odd(list(n)+[1,1],L)
    n=list(n)+[1,1]; P=lambda a,b: prI(n,a,b)
    Ge=sum(n[j]*P(j+1,L-1) for j in range(0,L-2,2)); e1=sum(n[j]*P(j+1,L) for j in range(1,L-1,2))
    g1=sum(n[j]*P(j+1,L-2) for j in range(0,L-2,2)); f1=1+sum(n[j]*P(j+1,L-2) for j in range(1,L-3,2))
    fs=[(Ge*(n[L]*(n[L-1]+1)+1)+n[L]*(2*e1+n[L-1]+2),(n[L-2]+1)*((2*n[L]+1)*g1+2*n[L]*f1))]
    e2=n[1]*P(2,L)+sum(n[j]*P(j+1,L) for j in range(2,L,2))
    fs.append((n[0]*n[1]*P(2,L+1)+n[L]*(2*e2+1)+sum(n[j]*P(j+1,L+1) for j in range(3,L-1,2)),
      (n[L-1]+1)*(n[0]*n[1]*P(2,L-1)+sum(n[j]*P(j+1,L-1) for j in range(3,L-1,2)))))
    d=dseq(n,L)
    for i in range(L):
        Pi=P(0,i); c=Pi-d[i]
        be=n[i]*(c*P(i+1,L)*(n[L]+2)+2*d[i]*P(i+1,L+1))+sum(n[j]*(P(j+1,L+1) if j%2==(L-1)%2 else P(j+1,L)) for j in range(i+1,L))
        fs.append((be,(2*n[i]*Pi+1)*P(i+1,L)-1))
    W=0
    for b,dd in fs:
        D=b*b+4*b-4*dd
        if D>=0: W=max(W,(b+math.sqrt(D))/2-1)
    return W
# blocks (lead, u, v)
B1=[(1,2,3),(5,6,4),(9,8,7)]; B2=[(10,11,12),(14,13,15),(18,16,17)]
def reduce(v):
    v=v[np.abs(v).max(1)>1e-12*max(1,np.abs(v).max())]
    if len(v)==0: return v
    if (v[:,0]<=1e-12*np.abs(v).max(1)).any(): return None
    v=v/v[:,:1]; sc=np.abs(v[:,1:]).max(0)+1e-300
    p=np.unique(np.round(v[:,1:]/sc,13),axis=0)
    if len(p)>3 and np.linalg.matrix_rank(p-p[0],tol=1e-10)==2:
        try: p=p[ConvexHull(p).vertices]
        except Exception: pass
    return np.hstack([np.ones((len(p),1)),p*sc])
def lift(b,v):
    R=np.zeros((len(v),20)); 
    for i,x in enumerate(b): R[:,x]=v[:,i]
    return R
def merge(acc,rows,Bs):
    for i,b in enumerate(Bs): acc[i].append(rows[:,b])
def fin(acc):
    o=[]
    for a in acc:
        if not a: o.append(np.zeros((0,3))); continue
        r=reduce(np.vstack(a))
        if r is None: return None
        o.append(r)
    return o
def run(ns,W,keep=False):
    L_=len(ns)-1
    st=np.array([mat(E,ns[0],W)[1] for E in F])
    a1=[[],[],[]]; merge(a1,st,B1); c1=fin(a1); c2=None
    hist=[(c1,None)]; worst=1e9
    for s in range(1,L_):
        n1=[[],[],[]]; n2=[[],[],[]]
        if s<=L_-1:
            for E in M11: 
                A=mat(E,ns[s],W)
                for b,v in zip(B1,c1):
                    if len(v): merge(n1,lift(b,v)@A,B1)
            for E in M12:
                A=mat(E,ns[s],W)
                for b,v in zip(B1,c1):
                    if len(v): merge(n2,lift(b,v)@A,B2)
            if c2 is not None:
                for E in M22:
                    A=mat(E,ns[s],W)
                    for b,v in zip(B2,c2):
                        if len(v): merge(n2,lift(b,v)@A,B2)
        c1,c2=fin(n1),fin(n2)
        if c1 is None or c2 is None: return -1 if not keep else (-1,hist)
        hist.append((c1,c2))
    res=[1e9]*3
    for E in L2:
        r=mat(E,ns[L_],W)[:,19]
        for i,(b,v) in enumerate(zip(B2,c2)):
            if len(v):
                R=lift(b,v); q=R@r; a=np.abs(R)@np.abs(r); ok=a>0
                if ok.any(): res[i]=min(res[i],(q[ok]/a[ok]).min())
    return (min(res) if not keep else (res,hist))
def red(v):   # rays; first coordinate lead >0 or the pure-q ray
    v=v[np.abs(v).max(1)>0]
    if len(v)==0: return v
    lead=v[:,0]; ok=lead>1e-13*np.abs(v).max(1)
    pure=v[~ok]
    if len(pure) and (np.abs(pure[:,1:3])>1e-12*np.abs(pure).max(1)[:,None]).any(): return None
    a=v[ok]; a=a/a[:,:1]
    if len(a)==0: return a
    sc=np.abs(a[:,1:]).max(0)+1e-300; p=np.unique(np.round(a[:,1:]/sc,12),axis=0)
    r=np.linalg.matrix_rank(p-p[0],tol=1e-9) if len(p)>1 else 0
    if r==p.shape[1] and len(p)>r+1:
        try: p=p[ConvexHull(p,qhull_options='Qt').vertices]
        except Exception: pass
    return np.hstack([np.ones((len(p),1)),p*sc])
C1=[(1,2,3),(5,6,4),(9,8,7)]; C2=[(10,11,12,18),(14,13,15,18),(18,16,17)]
def lift4(b,v):
    R=np.zeros((len(v),20))
    for i,x in enumerate(b): R[:,x]=v[:,i]
    return R
def fin4(acc):
    o=[red(np.vstack(a)) if a else np.zeros((0,3)) for a in acc]
    return None if any(x is None for x in o) else o
def run4(ns,W,jmax=None,jmin=1):
    L_=len(ns)-1; jmax=L_-3 if jmax is None else jmax
    st=np.array([mat(E,ns[0],W)[1] for E in F]); a=[[],[],[]]; merge(a,st,C1); c1=fin4(a); c2=[np.zeros((0,4)),np.zeros((0,4)),np.zeros((0,3))]
    H=[]
    for s in range(1,L_):
        n1=[[],[],[]]; n2=[[],[],[]]
        for E in M11:
            A=mat(E,ns[s],W)
            for b,v in zip(C1,c1):
                if len(v): merge(n1,lift4(b,v)@A,C1)
        if jmin<=s<=jmax:
            for E in M12:
                A=mat(E,ns[s],W)
                for b,v in zip(C1,c1):
                    if len(v): merge(n2,lift4(b,v)@A,C2)
        for E in M22:
            A=mat(E,ns[s],W)
            for i,(b,v) in enumerate(zip(C2,c2)):
                if len(v):
                    R=lift4(b,v)@A
                    # q is carried with the lead block; only block i (and KP) receive rows
                    n2[i].append(R[:,C2[i]]); 
                    if i<2: n2[2].append(R[:,C2[2]]*0+ (R[:,C2[2]]-lift4((18,),v[:,3:4])@A[:,C2[2]]))
        c1,c2=fin4(n1),fin4(n2)
        if c1 is None or c2 is None: return [-1]*3,H
        H.append((c1,c2))
    res=[1e9]*3
    for E in L2:
        r=mat(E,ns[L_],W)[:,19]
        kp=c2[2]; rho=(kp@r[[18,16,17]]).min() if len(kp) else 0
        res[2]=min(res[2],rho)
        for i in range(2):
            v=c2[i]
            if len(v):
                q=v[:,:3]@r[list(C2[i][:3])]+rho*v[:,3]; a=np.abs(v[:,:3])@np.abs(r[list(C2[i][:3])])+abs(rho)*v[:,3]; ok=a>0
                if ok.any(): res[i]=min(res[i],(q[ok]/a[ok]).min())
    return res,H

SH=1/3.
def hull(p):
    r=np.linalg.matrix_rank(p-p[0],tol=1e-9) if len(p)>1 else 0
    if r==p.shape[1] and len(p)>r+2:
        try: return p[ConvexHull(p,qhull_options='QJ').vertices]
        except Exception: return p
    return p
def red5(v,k):  # first k columns: block; the rest: helper leads (more is better)
    v=v[np.abs(v[:,:k]).max(1)>1e-11*np.abs(v).max()*0]
    v=v[np.abs(v[:,:k]).max(1)>0]
    if len(v)==0: return v
    if (v[:,0]<=1e-13*np.abs(v[:,:k]).max(1)).any(): return None
    a=v/v[:,:1]; 
    a[:,k:]=np.minimum(a[:,k:],1e6)
    sc=np.abs(a[:,1:]).max(0)+1e-300; p=np.unique(np.round(a[:,1:]/sc,11),axis=0)
    p=hull(p); return np.hstack([np.ones((len(p),1)),p*sc])
U=(1,2,3); K=(5,6,4); P=(9,8,7); KU=(10,11,12); PU=(14,13,15); KP=(18,16,17)
def clean(A): 
    return A
def run5(ns,W,jmax=None,jmin=1,trace=False):
    L_=len(ns)-1; jmax=L_-3 if jmax is None else jmax
    st=np.array([mat(E,ns[0],W)[1] for E in F])
    u=red5(st[:,[1,2,3,5,9]],3); k=red5(st[:,K],3); p=red5(st[:,P],3)
    ku=pu=np.zeros((0,4)); kp=np.zeros((0,3)); H=[(u,k,p,ku,pu,kp)]
    def V(b,v): return lift4(b,v[:,:3])
    for s in range(1,L_):
        nu,nk,np_,nku,npu,nkp=[],[],[],[],[],[]
        for E in M11:
            A=mat(E,ns[s],W); a=V(U,u)@A
            dk=(V(K,k)@A[:,5]).min(); dp=(V(P,p)@A[:,9]).min()
            nu.append(np.column_stack([a[:,U],a[:,5]+u[:,3]*dk,a[:,9]+u[:,4]*dp]))
            nk+= [a[:,K],(V(K,k)@A)[:,K]]; np_+=[a[:,P],(V(P,p)@A)[:,P]]
        if jmin<=s<=jmax:
            for E in M12:
                A=mat(E,ns[s],W); a=V(U,u)@A
                qk=(V(K,k)@A[:,18]).min(); qp=(V(P,p)@A[:,18]).min()
                q=a[:,18]*SH+SH*(u[:,3]*qk+u[:,4]*qp)
                nku.append(np.column_stack([a[:,KU],q])); npu.append(np.column_stack([a[:,PU],q])); nkp.append(a[:,KP])
                for b,v in((K,k),(P,p)):
                    a=V(b,v)@A
                    nku.append(np.column_stack([a[:,KU],SH*a[:,18]])); npu.append(np.column_stack([a[:,PU],SH*a[:,18]])); nkp.append(a[:,KP])
        for E in M22:
            A=mat(E,ns[s],W); g=(V(KP,kp)@A[:,18]).min() if len(kp) else 0
            for b,v,o in((KU,ku,nku),(PU,pu,npu)):
                if len(v):
                    a=V(b,v)@A; o.append(np.column_stack([a[:,b],a[:,18]+v[:,3]*g])); nkp.append(a[:,KP])
            if len(kp): nkp.append((V(KP,kp)@A)[:,KP])
        R=lambda x,k,d: red5(np.vstack(x),k) if x else np.zeros((0,d))
        u,k,p,ku,pu,kp=R(nu,3,5),R(nk,3,3),R(np_,3,3),R(nku,3,4),R(npu,3,4),R(nkp,3,3)
        if any(x is None for x in (u,k,p,ku,pu,kp)): return [-1]*3,H
        H.append((u,k,p,ku,pu,kp))
    res=[1e9]*3; arg=[None]*3
    for t,E in enumerate(L2):
        r=mat(E,ns[L_],W)[:,19]
        rho=(kp@r[list(KP)]).min() if len(kp) else 0; res[2]=min(res[2],rho)
        for i,(b,v) in enumerate(((KU,ku),(PU,pu))):
            q=v[:,:3]@r[list(b)]+rho*v[:,3]; a=np.abs(v[:,:3])@np.abs(r[list(b)])+abs(rho)*v[:,3]; ok=a>0
            if ok.any():
                z=np.where(ok,q/np.where(ok,a,1),9); m=z.min()
                if m<res[i]: res[i]=m; arg[i]=(v[z.argmin()],r[list(b)],rho)
    return (res,H,arg) if trace else (res,H)
if __name__=='__main__':
    for ns in [[1]*5,[1,1,1,1,3],[1,1,1,1,10],[1,1,1,1,1000],[3,2,1,4,50],[1]*6,[1,1,1,1,1,1000],[2,5,1,3,2,40],[1]*7,[1]*9]:
        W=wstar(ns); r,_,arg=run5(ns,W,trace=True); lo,hi=.05,4
        for _ in range(12):
            m=(lo+hi)/2
            if min(run5(ns,m*W)[0])>=-1e-10: hi=m
            else: lo=m
        print(ns,round(W,1),[round(float(x),6) for x in r],'crit',round(hi,4),flush=True)
        if min(r)<0: print('   ',arg[0])
