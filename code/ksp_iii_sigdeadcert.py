"""Symbolic sigma/eps certificate for the 72 DEAD post-rise KU forms on the open octagon at tier t = j-1:
  even t: y1, y2 <= X; y1, y2 >= -(X-1+e); |y1 +- y2| <= X + Z  (odd t: y -> -y);  e >= 0 the open overshoot.
Claim: kt > 0 and |kp| <= sigma' kt, |pt| <= eps' kt with Xh' = (n+1)(X+e)+n, sigma' = Xh'(W+1)/(W+1-Xh'), eps' = Xh'/(W+1-Xh'),
for W >= Xj + 2Zj + 2.  Linear-fractional in y -> vertices suffice.  Variables: Z = 1+zb, X = Z+1+a (a <= 2Z-2 not used), e, n = 1+p, W."""
import sys, sympy as sp
sys.argv=["x","4","1"]
from ksp_iii_risetab import RISE, y1, y2, c, d1, d2, p, q1, q2, n, W
F=set()
for k,vb,l in RISE:
    r=tuple(sp.expand(x.subs({c:0,d1:0,d2:0,p:0,q1:0,q2:0})) for x in l[0:3])
    if any(x!=0 for x in r): F.add(r)
F=sorted(F,key=str)
a,zb,tau,pp,w=sp.symbols('a zb tau pp w',nonnegative=True); VV=(a,zb,tau,pp,w)
Z=1+zb; X=Z+1+a; nn=1+pp; e=(Z+1)/2*tau/(1+tau)   # 0 <= e <= (Z+1)/2
def nonneg(ex):
    ex=sp.together(ex); num,den=sp.fraction(ex); ex=sp.expand(num*sp.sign(sp.expand(den).subs({v:1 for v in VV})))
    return ex==0 or all(co>=0 for co in sp.Poly(ex,*VV).coeffs())
res={}
for todd in (0,1):
    Xj=(nn+1)*X+nn*(1-todd); Zj=(nn+1)*Z+nn*todd
    Wv=Xj+2*Zj+2+w
    s=X-1+e
    Vs=[(X,Z),(Z,X),(X,-Z),(Z+1-e,-s),(-s,-(Z+1-e)),(-(Z+1-e),-s),(-s,Z+1-e),(-Z,X)]
    if todd: Vs=[(-u,-v) for u,v in Vs]
    Xq=(nn+1)*(X+e)+nn; Dq=Wv+1-Xq
    for i,(kt,pt,kp) in enumerate(F):
        ok=True; why=[]
        for (u,v) in Vs:
            sub={y1:u,y2:v,n:nn,W:Wv}
            KT=kt.subs(sub); PT=pt.subs(sub); KP=kp.subs(sub)
            for nm,ex in (("kt",KT-1),("s+",Xq*(Wv+1)*KT-Dq*KP),("s-",Xq*(Wv+1)*KT+Dq*KP),("e+",Xq*KT-Dq*PT),("e-",Xq*KT+Dq*PT)):
                if not nonneg(ex): ok=False; why.append((nm,(u,v)))
        res[(todd,i)]=(ok,why[:3])
bad=[(k,v) for k,v in res.items() if not v[0]]
print("cases",len(res),"failing",len(bad))
for k,v in bad[:20]: print(k,F[k[1]],v[1])
