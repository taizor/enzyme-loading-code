"""Irreversible catalysis: E+S <-> C -> E+P.  Even circuits, all substrates N sites; the proof's state (S empty).  Also unequal loadings."""
import numpy as np
class Net:
    """substrates: list of (n, kinase, phosphatase); enzymes are strings. complexes (t,i,E): E + S_{i-1} <-> C <-> E + S_i"""
    def __init__(s,subs):
        s.subs=subs; s.E=sorted({e for _,k,p in subs for e in(k,p)}); s.sp=[('E',e) for e in s.E]
        for t,(n,_,_) in enumerate(subs): s.sp+=[('S',t,i) for i in range(n+1)]
        s.C=[(t,i,e) for t,(n,k,p) in enumerate(subs) for i in range(1,n+1) for e in(k,p)]
        s.sp+=[('C',)+c for c in s.C]; s.ix={a:i for i,a in enumerate(s.sp)}; N=len(s.sp)
        S=[];R=[]
        for t,i,e in s.C:
            E=s.ix['E',e];c=s.ix['C',t,i,e]
            for f in(i-1,i):
                a=s.ix['S',t,f]; v=np.zeros(N);v[[E,a]]=-1;v[c]=1;r=np.zeros(N);r[[E,a]]=1;q=np.zeros(N);q[c]=1
                S+=[v,-v];R+=[r,q]
        s.S=np.array(S).T;s.R=np.array(R);s.r=np.linalg.matrix_rank(s.S)
        s.L=[]
        for e in s.E: v=np.zeros(N);v[s.ix['E',e]]=1; [v.__setitem__(s.ix[('C',)+c],1) for c in s.C if c[2]==e]; s.L.append(v)
        for t,(n,_,_) in enumerate(subs):
            v=np.zeros(N); [v.__setitem__(s.ix['S',t,i],1) for i in range(n+1)]; [v.__setitem__(s.ix[('C',)+c],1) for c in s.C if c[0]==t]; s.L.append(v)
        s.L=np.array(s.L); s.Q=np.linalg.qr(s.S)[0]; u,_,_=np.linalg.svd(s.S); s.B=u[:,:s.r]
    def J(s,w,x): return s.S@(w[:,None]*s.R)/x
    def M(s,w,x): return s.B.T@s.J(w,x)@s.B
    def sign(s,w,x): return np.linalg.slogdet(-s.M(w,x))[0]
    def load(s,x): return {e:sum(x[s.ix[('C',)+c]] for c in s.C if c[2]==e)/x[s.ix['E',e]] for e in s.E}

from scipy.optimize import linprog
rng=np.random.default_rng(1)
def build(sizes,W,irr,ws=None):
    k=len(sizes); subs=[(n,f'c{t}',f'c{(t+1)%k}') if t%2==0 else (n,f'c{(t+1)%k}',f'c{t}') for t,n in enumerate(sizes)]
    net=Net(subs); W=np.broadcast_to(np.array(W,float),(k,)); 
    # raise all omega by s until the product is 1
    lo,hi=0,50
    f=lambda s:np.prod([(W[i]+1+s-sizes[i])/sizes[i] for i in range(k)])-1
    for _ in range(200):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    s=hi; v=[1.]
    for i in range(k-1): v.append(-(W[i]+1+s-sizes[i])/sizes[i]*v[-1])
    z=np.zeros(len(net.sp)); 
    for i in range(k): z[net.ix['E',f'c{i}']]=v[i]
    w=[]; q={}
    for t,(n,K,P) in enumerate(subs):
        zk,zp=z[net.ix['E',K]],z[net.ix['E',P]]; d=(zk-zp); eps=0. if irr else 5e-4; r=(2+eps)/(2+3*eps)   # rho of the fluxes below
        a=v[t]; e=s*abs(a)/4; ext=-np.sign(a)*((W[t]+1)*abs(a)+e)     # extreme value at the end where c_t binds
        first=K==f'c{t}'
        base=ext if first else ext-n*d*r
        for i in range(n+1): z[net.ix['S',t,i]]=base+i*d*r
    for (t,i,e) in net.C:
        n,K,P=subs[t]; kin=e==K
        # one-way fluxes on: S_{i-1}->C, C->S_{i-1}, S_i->C, C->S_i ; net flux 1 from i-1 to i for the kinase
        if kin: fl=(2.,1.,eps,1+eps)
        else: fl=(eps,1+eps,2.,1.)
        w+=list(fl); a=fl[0]/(fl[0]+fl[2]); z[net.ix['C',t,i,e]]=z[net.ix['E',e]]+a*z[net.ix['S',t,i-1]]+(1-a)*z[net.ix['S',t,i]]
    w=np.array(w); res=abs(net.S@w).max(),abs(net.S@(w*(net.R@z))).max()
    N=len(net.sp); A=[]
    for i in range(k):
        g=np.zeros(N); g[net.ix['E',f'c{i}']]=-1
        for c in net.C:
            if c[2]==f'c{i}': g[net.ix[('C',)+c]]=W[i]
        A.append(g)
    A=np.array(A); r=linprog(np.r_[np.zeros(N),-1],A_ub=np.block([[A,np.zeros((k,1))],[-np.eye(N),np.ones((N,1))]]),b_ub=np.zeros(k+N),A_eq=np.c_[np.r_[net.L*z,np.ones((1,N))],np.zeros(len(net.L)+1)],b_eq=np.r_[np.zeros(len(net.L)),1.],bounds=[(0,None)]*(N+1))
    if r.status: return net,res,None,None
    x=r.x[:N]; best=None
    for _ in range(4000):
        y=x*np.exp(rng.normal(0,.01,N))
        if net.sign(w,y)<0:
            l=net.load(y); m=max(l[f'c{i}']*W[i] for i in range(k))
            if best is None or m<best[0]: best=(m,l)
    return net,res,x.min(),best
for irr in(True,False):
    for sizes,W in[((1,1),.97),((1,1,1,1),.97),((1,)*6,.97),((2,2),2.95),((2,1,2,1),1.95),((3,3),4.95),((1,1,1,1),(.45,2.,.45,2.))]:
        n,res,mn,b=build(sizes,W,irr); 
        print('irr' if irr else 'rev',sizes,W,'steady/kernel',['%.0e'%a for a in res],'min x',mn,'wrong sign:',b and (round(b[0],3),'phi',[round(a/(1+a),3) for a in b[1].values()],'prod loads',round(np.prod(list(b[1].values())),3)))
