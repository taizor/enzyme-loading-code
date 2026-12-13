import sys, time, pickle; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, flint, core_d as K
exec(open('/tmp/w/u_pilot.py').read().split("fails=[]")[0].split("T=pickle.load")[0])
a,b,c=sp.symbols('a b c',positive=True); W=K.W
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
nonneg=lambda p: p.is_zero() or min(int(x) for x in p.coeffs())>=0
def sgn(p):
    if p.is_zero(): return 0
    if nonneg(p): return 1
    if nonneg(-p): return -1
    return None
def test(sf,d1,d2):
    """True if s_f - h(d) >= 0 proved for both parities of the cut"""
    s1,s2=sgn(d1),sgn(d2)
    if s1 is None or s2 is None: return 'sign'
    m1,m2=s1*d1,s2*d2          # moduli
    o=sgn(m1-m2)               # order
    orders=[(m1,m2,0)] if o==1 or o==0 else ([(m2,m1,1)] if o==-1 else [(m1,m2,0),(m2,m1,1)])
    for par in (0,1):          # parity of the cut t
        for M,m,big in orders:
            comp_big = s1 if big==0 else s2   # sign of the larger-modulus component
            if s1*s2<0 or (s1==0)!=(s2==0) or (s1==0 and s2==0):
                if s1==0 and s2==0: bnd=0*one
                else:
                    pos_is_big = comp_big>0
                    larger = pos_is_big if par==0 else (not pos_is_big)
                    bnd = Xp*M+Zp*m if larger else (Xp-1)*M+(Zp+1)*m
            else:
                plus = s1>0
                larger = plus if par==0 else (not plus)
                bnd = Xp*M if larger else (Xp-1)*M
            if not nonneg(sf-bnd): return False
    return True
fails=pickle.load(open('/tmp/w/u_fails.pkl','rb'))
res={}
left=[]
for u in fails:
    sf,s1,s2=(tofl(x) for x in u)
    r=test(sf,-s1,-s2)
    res[r]=res.get(r,0)+1
    if r is not True: left.append(u)
print(res)
pickle.dump(left,open('/tmp/w/u_left.pkl','wb'))
for u in left[:6]: print([sp.factor(x) for x in u])
