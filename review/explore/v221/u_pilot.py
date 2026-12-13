import sys, time, pickle; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, flint, core_d as K
t0=time.time()
T=pickle.load(open('/tmp/w/rise2_tails.pkl','rb'))
a,b,c=sp.symbols('a b c',positive=True); W=K.W
U={}
for t in T:
    if any(e!=0 for e in t[0:3]): U.setdefault(t[0:3],t)
print('U parts',len(U),flush=True)
V=('A','B','C','N0','S0','S1','w')
ctx=flint.fmpz_mpoly_ctx.get(V,'lex'); A,B,C,N0,S0,S1,w=ctx.gens(); one=ctx.from_dict({(0,)*7:1})
fa,fb,fc,n0=1+A,1+B,1+C,1+N0
Pi=1+S0+S1; Pp=(n0+1)*Pi; Xp=(n0+1)*Pi+S0; Zp=n0*Pi+S1
fz=fb*((fa+1)*Pp*(fc+2)+fc*((fa+1)*S0+1))+w; fW=fz-1
def tofl(e):
    P=sp.Poly(sp.expand(e),a,b,c,W); r=0*one
    for mon,co in P.terms():
        t=one*int(co)
        for base,k in zip((fa,fb,fc,fW),mon):
            if k: t=t*base**k
        r=r+t
    return r
absp=lambda p: p if p.is_zero() else ctx.from_dict({m:abs(int(x)) for m,x in zip(p.monoms(),p.coeffs())})
nonneg=lambda p: p.is_zero() or min(int(x) for x in p.coeffs())>=0
fails=[]
for i,(u,t) in enumerate(U.items()):
    sf,s1,s2=(tofl(x) for x in u)
    if not nonneg(sf - Xp*(absp(s1)+absp(s2))): fails.append(u)
    if i%5000==0: print(i,len(fails),round(time.time()-t0),flush=True)
print('crude fails',len(fails),round(time.time()-t0))
pickle.dump(fails,open('/tmp/w/u_fails.pkl','wb'))
