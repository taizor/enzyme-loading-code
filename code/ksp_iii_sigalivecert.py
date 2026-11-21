"""Symbolic sigma'/eps' certificate for ALL post-rise KU forms (121: dead and alive) on
  y in the open octagon (tier t = j-1), and, for a live K row (P row mirrored): c = +-1, d1 >= A := W - X - e,
  |d2| <= rho d1, rho = (X+e)/(W-X-e)  (the K box, numerical: ksp_iii_kbox.py).
Each inequality phi >= 0 (phi in {kt, sigma' kt -+ kp, eps' kt -+ pt}, cleared of denominators) is affine in (y, c, d1, d2):
  d2 = +-rho d1 is worst; phi = phi0 + phi1 d1 with phi1 >= 0 and phi0 + phi1 A >= 0 (A rho = X + e) at the 8 octagon vertices."""
import sys, sympy as sp
_ARGV=sys.argv[:]; sys.argv=["x","4","1"]
from ksp_iii_risetab import RISE, y1, y2, c, d1, d2, p, q1, q2, n, W
a,zb,tau,pp,w=sp.symbols('a zb tau pp w',nonnegative=True); VV=(a,zb,tau,pp,w)
E=sp.Symbol('E'); Z=1+zb; X=Z+1+a; nn=1+pp; e=E   # E = (Z+1) tau / (2(1+tau)) substituted homogeneously below
def nonneg(ex):
    ex=sp.expand(ex)
    if ex==0: return True
    PE=sp.Poly(ex,E); dg=PE.degree()
    num=sum(cf*((Z+1)*tau)**k*(2*(1+tau))**(dg-k) for (k,),cf in PE.terms())
    num=sp.expand(num)
    return num==0 or all(co>=0 for co in sp.Poly(num,*VV).coeffs())
forms=set()
for k,vb,l in RISE:
    forms.add(tuple(sp.expand(x) for x in l[0:3]))
forms=sorted(forms,key=str)
fails=[]; ncase=0
import sys as _s
for todd in ((int(_ARGV[1]),) if len(_ARGV)>1 else (0,1)):
    Xj=(nn+1)*X+nn*(1-todd); Zj=(nn+1)*Z+nn*todd
    Wv=Xj+2*Zj+2+w
    s=X-1+e
    Vs=[(X,Z),(Z,X),(X,-Z),(Z+1-e,-s),(-s,-(Z+1-e)),(-(Z+1-e),-s),(-s,Z+1-e),(-Z,X)]
    if todd: Vs=[(-u,-v) for u,v in Vs]
    Xq=(nn+1)*(X+e)+nn; Dq=Wv+1-Xq
    A=Wv-X-e
    for fi,(kt,pt,kp) in enumerate(forms):
        hasK=any(x.has(c,d1,d2) for x in (kt,pt,kp)); hasP=any(x.has(p,q1,q2) for x in (kt,pt,kp))
        regimes=[]   # dead regime: Proposition 166 (ksp_iii_sigdeadcert.py)
        if hasK: regimes+= [ {c:cs,p:0,q1:0,q2:0,'K':ds} for cs in (1,-1) for ds in (1,-1)]
        if hasP: regimes+= [ {p:cs,c:0,d1:0,d2:0,'P':ds} for cs in (1,-1) for ds in (1,-1)]
        exprs=lambda KT,PT,KP: [("kt",KT),("s+",Xq*(Wv+1)*KT-Dq*KP),("s-",Xq*(Wv+1)*KT+Dq*KP),("e+",Xq*KT-Dq*PT),("e-",Xq*KT+Dq*PT)]
        for reg in regimes:
            ncase+=1
            dd=sp.Symbol('dd')
            sub={kk:vv for kk,vv in reg.items() if not isinstance(kk,str)}
            if 'K' in reg: sub.update({d1:A*dd, d2:reg['K']*(X+e)*dd})
            if 'P' in reg: sub.update({q2:A*dd, q1:reg['P']*(X+e)*dd})
            for (u,v) in Vs:
                sub2=dict(sub); sub2.update({y1:u,y2:v,n:nn,W:Wv})
                for nm,ex in exprs(kt.subs(sub2),pt.subs(sub2),kp.subs(sub2)):
                    ex=sp.expand(ex)
                    if 'K' in reg or 'P' in reg:
                        P1=sp.expand(sp.diff(ex,dd)); P0=sp.expand(ex.subs(dd,0))
                        ok=nonneg(P1) and nonneg(P0+P1)   # d1 = A dd, dd >= 1
                    else: ok=nonneg(ex)
                    if not ok: fails.append((todd,fi,nm,str(reg),(u,v)))
print("forms",len(forms),"cases",ncase,"failures",len(fails))
seen=set()
for f in fails:
    if (f[1],f[2]) in seen: continue
    seen.add((f[1],f[2])); print(f[:4], forms[f[1]])
    if len(seen)>15: break
