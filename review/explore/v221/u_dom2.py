import sys, time, pickle, itertools; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, flint, core_d as K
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
def region(fa,fb,fc,todd,lam):
    n0=EX['n0']; S0_=EX['S0']; S1_=EX['S1']; Pi=1+S0_+S1_; Pp=(n0+1)*Pi; Xp=(n0+1)*Pi+S0_; Zp=n0*Pi+S1_
    d=(fa+1)*S0_+(1 if todd else fa)
    bL1=fb*((fa+1)*Pp*(fc+2)+fc*d)
    if todd:   # L even: X_{L-2} = (a+1) X', X_{L-1} = (b+1) X_{L-2} + b, Pi_L = (b+1)(a+1) Pi'
        XL1=(fb+1)*(fa+1)*Xp+fb; bL=2*(fb+1)*(fa+1)*Pp+(fc-1)*XL1-1
    else:
        X=(fa+1)*Xp+fa; Z=(fa+1)*Zp; bL=fc*(fb+1)*X+Z+fc
    z=lam*bL1+(1-lam)*bL+w
    return Xp,Zp,z-1
def tofl(e,fa,fb,fc,fW):
    P=sp.Poly(sp.expand(e),a,b,c,W); r=0*one
    for mon,co in P.terms():
        t=one*int(co)
        for base,k in zip((fa,fb,fc,fW),mon):
            if k: t=t*base**k
        r=r+t
    return r
def bound_ok(sf,d1,d2,Xp,Zp,par):
    s1,s2=sgn(d1),sgn(d2)
    if s1 is None or s2 is None: return False
    m1,m2=s1*d1,s2*d2; o=sgn(m1-m2)
    orders=[(m1,m2,0)] if o in (0,1) else ([(m2,m1,1)] if o==-1 else [(m1,m2,0),(m2,m1,1)])
    for M,m,big in orders:
        if s1==0 and s2==0: bnd=0*one
        elif s1*s2<0 or (s1==0)!=(s2==0):
            cb=s1 if big==0 else s2
            larger=(cb>0) if par==0 else not (cb>0)
            bnd=Xp*M+Zp*m if larger else (Xp-1)*M+(Zp+1)*m
        else:
            larger=(s1>0) if par==0 else not (s1>0)
            bnd=Xp*M if larger else (Xp-1)*M
        if not nonneg(sf-bnd): return False
    return True
LAMS=[flint.fmpq(k,8) for k in range(9)]
def prove(u,fa,fb,fc):
    for todd in (0,1):     # cut parity = T parity (t = L - 3)
        par=todd
        ok=False
        for lam in LAMS:
            Xp,Zp,fW=region(fa,fb,fc,todd,one*lam)
            sf,s1,s2=(tofl(x,fa,fb,fc,fW) for x in u)
            if bound_ok(sf,-s1,-s2,Xp,Zp,par): ok=True; break
        if not ok: return False
    return True
EX={'n0':1+N0,'S0':S0,'S1':S1}
still=[]; nsplit=0
for i,u in enumerate(left):
    if prove(u,1+A,1+B,1+C): continue
    ok=True
    for va,vb,vc,vn,v0,v1 in itertools.product((1,2,None),(1,2,None),(1,2,None),(1,None),(0,None),(0,None)):
        fa=one*va if va else 3+A; fb=one*vb if vb else 3+B; fc=one*vc if vc else 3+C
        EX['n0']=one*vn if vn else 2+N0; EX['S0']=0*one if v0==0 else 1+S0; EX['S1']=0*one if v1==0 else 1+S1
        r=prove(u,fa,fb,fc)
        EX['n0']=1+N0; EX['S0']=S0; EX['S1']=S1
        if not r: ok=False; break
    if ok: nsplit+=1
    else: still.append(u)
    if i%500==0: print(i,len(still),round(time.time()-t0),flush=True)
print('closed with splits',nsplit,'still',len(still),round(time.time()-t0))
pickle.dump(still,open(sys.argv[2],'wb'))
