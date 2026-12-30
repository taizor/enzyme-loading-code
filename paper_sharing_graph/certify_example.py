"""Computer-assisted proof that the example has three positive steady states with the stated stability (interval arithmetic, 40 digits).
Every norm and every error bound is computed with outward rounding.  The program ends with exit code 1 if a check fails.
Eigenvalues: V, W, E are approximate eigenvectors, their inverse, and eigenvalues of A.  If q = |I-WV| < 1 (row-sum norm), V is invertible and
|V^-1 A V - diag E| <= |W(AV - V diag E)|/(1-q) = rr.  By Gershgorin's theorem (with its count, by continuity) A has as many eigenvalues with
positive (negative) real part as there are entries of E with real part > rr (< -rr), if no real part of E lies in [-rr,rr].
Needs numpy and mpmath.  Run: python3 certify_example.py"""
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


import mpmath as mp
from mpmath import iv
mp.mp.dps=40; iv.dps=40
F=(1e4,10,.1,10);G=(50,500,500,2e4)
from fractions import Fraction as Q
k=consts(F,G); kq=[Q(repr(float(a))) if '.' in repr(float(a)) else Q(int(a)) for a in k]
R=net.R.astype(int);S=net.S.astype(int);L=net.L.astype(int);n=len(net.sp);tot=[Q(1,20)]*4+[Q(1)]*4
sel=[]
for i in range(n):
    if np.linalg.matrix_rank(net.S[sel+[i]])==len(sel)+1: sel.append(i)
I=lambda q:iv.mpf(q.numerator)/q.denominator
ki=[I(a) for a in kq]; ti=[I(a) for a in tot]
def fun(u):
    v=[]
    for j in range(len(k)):
        a=ki[j]
        for i in range(n):
            if R[j,i]: a=a*u[i]
        v.append(a)
    out=[]
    for i in sel: out.append(sum((int(S[i,j])*v[j] for j in range(len(k)) if S[i,j]),iv.mpf(0)))
    for l in range(8): out.append(sum((u[i] for i in range(n) if L[l,i]),iv.mpf(0))-ti[l])
    return out
def dv(u):  # derivative of the rates
    D=[[iv.mpf(0)]*n for _ in k]
    for j in range(len(k)):
        idx=[i for i in range(n) if R[j,i]]
        for i in idx:
            a=ki[j]
            for m in idx:
                if m!=i: a=a*u[m]
            D[j][i]=a
    return D
def matS(rows,D): return [[sum((int(S[i,j])*D[j][m] for j in range(len(k)) if S[i,j]),iv.mpf(0)) for m in range(n)] for i in rows]
def jac(u): return matS(sel,dv(u))+[[iv.mpf(int(L[l,m])) for m in range(n)] for l in range(8)]
mid=lambda x:mp.mpf(x.mid)
def mag(x):   # an interval whose upper end is an upper bound of the modulus; sums and quotients of such intervals are rounded outwards
    return mag(x.real)+mag(x.imag) if isinstance(x,iv.mpc) else iv.mpf(max(abs(mp.mpf(x.a)),abs(mp.mpf(x.b))))
up=lambda x:mp.mpf(x.b)
def rownorm(M): return max(up(sum((mag(a) for a in r),iv.mpf(0))) for r in M)
failed=[]
def check(name,ok):
    print(('ok     ' if ok else 'FAILED '),name)
    if not ok: failed.append(name)
check('12 independent rows of the stoichiometric matrix',len(sel)==12 and n==20)
def mul(A,B): return [[sum((A[i][l]*B[l][j] for l in range(len(B))),iv.mpf(0)) for j in range(len(B[0]))] for i in range(len(A))]
boxes=[]; signs=[]
for u,_ in states(F,G,.05,1.,n=60):
    c=[mp.mpf(a) for a in u]
    for _ in range(6):
        fc=[mid(a) for a in fun([iv.mpf(a) for a in c])]; J=mp.matrix([[mid(a) for a in r] for r in jac([iv.mpf(a) for a in c])])
        d=mp.lu_solve(J,mp.matrix(fc)); c=[c[i]-d[i] for i in range(n)]
    J=mp.matrix([[mid(a) for a in r] for r in jac([iv.mpf(a) for a in c])]); Y=J**-1; Yi=[[iv.mpf(Y[i,j]) for j in range(n)] for i in range(n)]
    rad=[a*mp.mpf(10)**-12 for a in c]; X=[iv.mpf([c[i]-rad[i],c[i]+rad[i]]) for i in range(n)]
    fc=fun([iv.mpf(a) for a in c]); YJ=mul(Yi,jac(X)); ok=True; K=[]
    for i in range(n):
        a=iv.mpf(c[i])-sum((Yi[i][j]*fc[j] for j in range(n)),iv.mpf(0))
        for j in range(n): a+=((1 if i==j else 0)-YJ[i][j])*(X[j]-c[j])
        K.append(a); ok&=(a.a>X[i].a and a.b<X[i].b)
    print('state',len(boxes)+1); check('Krawczyk: exactly one steady state in the box',bool(ok)); check('box positive',all(X[i].a>0 for i in range(n)))
    # eigenvalues of J on the class, in the coordinates of the species without the 8 replaced ones
    P=[net.ix['E',e] for e in net.E]+[net.ix['S',t,0] for t in range(4)]; Z=[i for i in range(n) if i not in P]
    Fu=matS(Z,dv(X))    # rows Z of S D(rates); on the class du_P = -L[:,Z] du_Z  (L[:,P]=identity)
    A=[[Fu[a][Z[b]]-sum((Fu[a][P[l]]*int(L[l,Z[b]]) for l in range(8) if L[l,Z[b]]),iv.mpf(0)) for b in range(len(Z))] for a in range(len(Z))]
    m=len(Z); E,V=mp.eig(mp.matrix([[mid(a) for a in r] for r in A]))
    W=V**-1; E=[mp.mpc(e) for e in E]; cx=lambda a:iv.mpc(iv.mpf(mp.re(a)),iv.mpf(mp.im(a)))
    Vi=[[cx(V[i,j]) for j in range(m)] for i in range(m)]; Wi=[[cx(W[i,j]) for j in range(m)] for i in range(m)]
    WV=mul(Wi,Vi); q=rownorm([[(1 if i==j else 0)-WV[i][j] for j in range(m)] for i in range(m)]); check('q = |I-WV| < 1, q <= '+mp.nstr(q,3),q<1)
    AV=mul(A,Vi); Rm=[[AV[i][j]-Vi[i][j]*cx(E[j]) for j in range(m)] for i in range(m)]; WR=mul(Wi,Rm)
    rr=up(iv.mpf(rownorm(WR))/(1-iv.mpf(q)))
    E=sorted((mp.re(e) for e in E),reverse=True); pos=sum(e>rr for e in E); neg=sum(e<-rr for e in E); signs.append((pos,neg))
    print('  real parts of the eigenvalues within',mp.nstr(rr,6),'of',[mp.nstr(e,6) for e in E]); check(f'no eigenvalue on the imaginary axis; {pos} with positive, {neg} with negative real part',pos+neg==m)
    b=[sum((X[net.ix[('C',)+cc]] for cc in net.C if cc[2]==e),iv.mpf(0))/iv.mpf(1)*20 for e in net.E]; print('  bound fractions',[mp.nstr(mid(a),8) for a in b]); boxes.append(X)
check('three boxes',len(boxes)==3)
check('boxes disjoint',all(any(a[i].b<b[i].a or b[i].b<a[i].a for i in range(n)) for x,a in enumerate(boxes) for b in boxes[:x]))
check('one saddle with one unstable direction and two stable states',sorted(signs)==[(0,12),(0,12),(1,11)])
print('ALL CHECKS PASSED' if not failed else 'FAILED: '+'; '.join(failed)); sys.exit(1 if failed else 0)
