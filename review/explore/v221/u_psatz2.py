import sys, time, pickle, itertools; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, flint, numpy as np, core_d as K
from scipy.optimize import linprog
from fractions import Fraction
a,b,c=sp.symbols('a b c',positive=True); W=K.W
V=('A','B','C','N0','S0','S1','w')
ctx=flint.fmpq_mpoly_ctx.get(V,'lex'); A,B,C,N0,S0,S1,w=ctx.gens(); one=ctx.from_dict({(0,)*7:1})
left=pickle.load(open(sys.argv[1],'rb')); t0=time.time()
def nonneg(p): return p.is_zero() or min(x for x in p.coeffs())>=0
def sgn(p):
    if p.is_zero(): return 0
    if nonneg(p): return 1
    if nonneg(-p): return -1
    return None
def forms(fa,fb,fc,todd):
    n0=1+N0; Pi=1+S0+S1; Pp=(n0+1)*Pi; Xp=(n0+1)*Pi+S0; Zp=n0*Pi+S1
    d=(fa+1)*S0+(1 if todd else fa)
    bL1=fb*((fa+1)*Pp*(fc+2)+fc*d)
    if todd:
        e=(fb+1)*(fa+1)*S0+fb
        bLL=(fc+1)*(fb+1)*((fa+1)*Zp+fa)+fc*(2*e+1); bmd=bLL-(fb+1)*((fa+1)*Zp+fa)
    else:
        X=(fa+1)*Xp+fa; Z=(fa+1)*Zp
        bLL=fc*(fb+1)*X+Z+fc; bmd=Z*fc*(fb-1)+2*fb*fc*(X-(fa+1)*Pp)+fb*fc
    dL2=S0+(0 if todd else 1)
    bL2=fa*((Pp-dL2)*(fb+1)*(fc+2)+2*dL2*(fb+1)*(fc+1))+fb*(fc+1)
    Spar,Soth=(S0,S1) if todd else (S1,S0)
    b0=n0*Pi*(fa+1)*(fb+1)*(fc+2)+(fa+1)*(fb+1)*((fc+1)*Spar+Soth)+fa*(fb+1)+fb*(fc+1)
    z=bL1+w
    G=[z*z-bL1*(z+1)+2*fb*(fa+1)*Pp, z*z-bLL*z-bmd]
    for be in (bL2,b0,bLL):
        G+= [z-be, w*(z-be), z*(z-be)]
    return Xp,Zp,Pp,z-1,G
def tofl(e,fa,fb,fc,fW):
    P=sp.Poly(sp.expand(e),a,b,c,W); r=0*one
    for mon,co in P.terms():
        t=one*int(co)
        for base,k in zip((fa,fb,fc,fW),mon):
            if k: t=t*base**k
        r=r+t
    return r

MON=None
def pieces(d1,d2,Xp,Zp,Pp,par):
    out=[]
    for s1 in (1,-1):
        for s2 in (1,-1):
            m1,m2=s1*d1,s2*d2
            for big in (0,1):
                M,m=(m1,m2) if big==0 else (m2,m1)
                if s1*s2<0:
                    cb=s1 if big==0 else s2; larger=(cb>0) if par==0 else not (cb>0)
                    bnd=Xp*M+Zp*m if larger else (Xp-1)*M+(Zp+1)*m
                else:
                    larger=(s1>0) if par==0 else not (s1>0)
                    bnd=(M-m)*(Xp if larger else Xp-1)+m*(Pp-1)
                out.append((bnd,[m1,m2,M-m]))
    return out
def certify(F,G):
    """find mu >= 0 with F - sum mu_k G_k having nonnegative coefficients (LP, then exact check)"""
    if nonneg(F): return []
    mons=set(F.monoms())
    for g in G: mons|=set(g.monoms())
    mons=sorted(mons); mi={m:i for i,m in enumerate(mons)}
    Amat=np.zeros((len(mons),len(G))); fv=np.zeros(len(mons))
    for m,x in zip(F.monoms(),F.coeffs()): fv[mi[m]]=float(x)
    for k,g in enumerate(G):
        for m,x in zip(g.monoms(),g.coeffs()): Amat[mi[m],k]=float(x)
    # F - A mu >= 0  <=>  A mu <= F
    sol=linprog(np.zeros(len(G)),A_ub=Amat,b_ub=fv,bounds=(0,None),method='highs')
    if sol.status!=0: return None
    for den in (1,2,4,8,16,64,256,1024):
        mu=[Fraction(x).limit_denominator(den) for x in sol.x]
        mu=[max(Fraction(0),x) for x in mu]
        R=F
        for x,g in zip(mu,G):
            if x: R=R-flint.fmpq(x.numerator,x.denominator)*g
        if nonneg(R): return mu
    return None

def prove(u,fa,fb,fc):
    cert=[]
    for todd in (0,1):
        Xp,Zp,Pp,fW,G=forms(fa,fb,fc,todd)
        sf,s1,s2=(tofl(x,fa,fb,fc,fW) for x in u)
        for bnd,pc in pieces(-s1,-s2,Xp,Zp,Pp,todd):
            F=sf-bnd
            if nonneg(F): cert.append([]); continue
            GG=[g*mo for g in G+pc for mo in MONS]
            mu=certify(F,GG)
            if mu is None: return None
            cert.append(mu)
    return cert
MONS=[one,A,B,C,N0,S0,S1,w]
still=[]; done={}
for i,u in enumerate(left):
    r=prove(u,1+A,1+B,1+C)
    if r is None:
        ok=True; certs=[]
        for va,vb,vc in itertools.product((1,2,None),repeat=3):
            fa=one*va if va else 3+A; fb=one*vb if vb else 3+B; fc=one*vc if vc else 3+C
            r2=prove(u,fa,fb,fc)
            if r2 is None: ok=False; break
            certs.append(r2)
        if ok: done[u]=('split',certs)
        else: still.append(u)
    else: done[u]=('base',r)
    if i%20==0: print(i,len(done),len(still),round(time.time()-t0),flush=True)
print('certified',len(done),'still',len(still),round(time.time()-t0))
pickle.dump((done,still),open(sys.argv[2],'wb'))
