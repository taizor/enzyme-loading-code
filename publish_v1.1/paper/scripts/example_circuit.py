"""The example of the section "A bistable circuit" (three positive steady states of a circuit of two kinases and two phosphatases) and values of omega*.
Needs numpy and mpmath.  Run: python3 example_circuit.py"""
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

"""Four enzymes c0..c3, four one-site substrates in a circuit: substrate t has the first enzyme c_t and the second enzyme c_{t+1}.
c0, c2 kinases, c1, c3 phosphatases. near form A_t (S0 if t even, S1 if t odd), far form B_t. All substrates get the same 8 constants."""
import numpy as np, sys
subs=[(1,f'c{t}',f'c{(t+1)%4}') if t%2==0 else (1,f'c{(t+1)%4}',f'c{t}') for t in range(4)]
net=Net(subs)
def consts(first,second):
    k=[]
    for (t,i,e) in net.C:
        c=first if e==f'c{t}' else second      # (onA, offA, onB, offB)
        k+=list(c) if t%2==0 else [c[2],c[3],c[0],c[1]]
    return np.array(k,float)
def newton(k,tot,u):
    B=net.B
    for it in range(400):
        v=k*np.prod(u[None,:]**net.R,axis=1); F=np.r_[B.T@(net.S@v),net.L@u-tot]; J=np.r_[B.T@(net.S@(v[:,None]*net.R)),net.L*u]
        s=np.linalg.norm(J,axis=1); d=np.linalg.solve(J/s[:,None],F/s); m=abs(d).max(); u=u*np.exp(-d*min(1,.5/m))
        if m<1e-13: break
    w=k*np.prod(u[None,:]**net.R,axis=1); ev=np.sort(np.linalg.eigvals(net.M(w,u)).real)[::-1]
    return u,m,ev
def start(E,S,l):
    u=np.zeros(len(net.sp))
    for a,e in enumerate(net.E): u[net.ix['E',e]]=E/(1+l[a])
    for t,i,e in net.C: u[net.ix['C',t,i,e]]=E*l[int(e[1])]/(1+l[int(e[1])])/2
    for t in range(4): u[net.ix['S',t,0]]=S*(.99 if t%2==0 else .01); u[net.ix['S',t,1]]=S-u[net.ix['S',t,0]]
    return u
def states(first,second,E,S,n=60,seed=0):
    k=consts(first,second); tot=np.array([E]*4+[S]*4); rng=np.random.default_rng(seed); out=[]
    for j in range(n):
        l=np.exp(rng.normal(0,1.2,4)); 
        if j==0:l=np.ones(4)
        u0=start(E,S,l)
        for t in range(4):
            q=10**rng.uniform(-3.5,-.3); A,B=(0,1) if t%2==0 else (1,0)
            u0[net.ix['S',t,A]]=S*(1-q);u0[net.ix['S',t,B]]=S*q
        try:u,m,ev=newton(k,tot,u0)
        except Exception: continue
        if m<1e-9 and not any(abs(u/o[0]-1).max()<1e-5 for o in out): out.append((u,ev))
    return out
def show(out):
    for u,ev in out: print('   loads',[round(float(a),3) for a in net.load(u).values()],'ev',np.round(ev[:2],4))

import mpmath as mp, itertools, math
F=(1e4,10,.1,10);G=(50,500,500,2e4);E=.05
out=states(F,G,E,1.,n=400); print(len(out)); show(out)
k=consts(F,G); mp.mp.dps=50
R=net.R.astype(int);S=net.S.astype(int);L=net.L.astype(int);n=len(net.sp);tot=[mp.mpf(1)/20]*4+[mp.mpf(1)]*4
sel=[]
for i in range(n):
    if np.linalg.matrix_rank(net.S[sel+[i]])==len(sel)+1: sel.append(i)
kk=[mp.mpf(repr(float(a))) for a in k]
for u,ev in out:
    u=[mp.mpf(a) for a in u]
    for it in range(12):
        v=[kk[j]*mp.fprod(u[i] for i in range(n) if R[j,i]) for j in range(len(k))]
        Fv=[mp.fsum(int(S[i,j])*v[j] for j in range(len(k)) if S[i,j]) for i in sel]+[mp.fsum(u[i] for i in range(n) if L[l,i])-tot[l] for l in range(8)]
        J=mp.zeros(n,n)
        for a,i in enumerate(sel):
            for j in range(len(k)):
                if S[i,j]:
                    for m in range(n):
                        if R[j,m]: J[a,m]+=int(S[i,j])*v[j]/u[m]
        for l in range(8):
            for m in range(n): J[net.r+l,m]=int(L[l,m])
        d=mp.lu_solve(J,mp.matrix(Fv)); u=[u[i]-d[i] for i in range(n)]
    print('last step',mp.nstr(max(abs(d[i]/u[i]) for i in range(n)),3),'min x',mp.nstr(min(u),3))
    x=np.array([float(a) for a in u]); w=k*np.prod(x[None,:]**net.R,axis=1); ev=np.sort(np.linalg.eigvals(net.M(w,x)).real)[::-1]
    print('  loads',[round(float(a),4) for a in net.load(x).values()],'eig',ev[:2],'positive',(ev>0).sum(),'far forms',[round(float(x[net.ix['S',t,1 if t%2==0 else 0]]),4) for t in range(4)])
# formula: largest critical number by brute force on graphs
def rho(n,w,s): return (w+n)/(n+1) if s else (w-n)/n
def crit(circuits,sizes):
    best=max(sizes)
    for c in circuits:
        for m in range(len(c)):
            if m%2==len(c)%2:
                for T in itertools.combinations(range(len(c)),m):
                    f=lambda w:math.prod(rho(c[i],w,i in T) for i in range(len(c)))-1
                    lo=max([c[i] for i in range(len(c)) if i not in T]);hi=2*max(c)+1
                    a,b=lo,hi
                    for _ in range(200):
                        q=(a+b)/2
                        if f(q)<0:a=q
                        else:b=q
                    best=max(best,b)
    return best
for name,c in[('pair 11',(1,1)),('tri 111',(1,1,1)),('sq 1111',(1,)*4),('5',(1,)*5),('7',(1,)*7),('pair 12',(1,2)),('pair 22',(2,2)),('sq 2111',(2,1,1,1)),('sq 2121',(2,1,2,1)),('sq 2211',(2,2,1,1)),('sq 2222',(2,)*4),('tri 222',(2,)*3)]:
    w=crit([c],c); print(name,'W*',round(w-1,4),'loading',round(1/(w-1),4))
print('second example, saddle closer to one half (numerical)'); show(states((2e4,100,.01,5),(1,2000,20,5000),.05,1.,n=300))
