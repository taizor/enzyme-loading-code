# exploration only (floating point or sampling); never a premise of a Lean proof
# level 1: U with the leads D1, Q2 (shares), K, P; level 2: KU with q, PU with q, KP
exec(open('exploration/phase42/p4lib.py').read())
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
def XZ(n,t):
    X=n[0]+1; Z=n[0]
    for s in range(1,t+1):
        X,Z=(n[s]+1)*X+(n[s] if s%2==1 else 0),(n[s]+1)*Z+(0 if s%2==1 else n[s])
    return X,Z
