"""Octagon lemma for open prefixes (U ratios), induction step t-1 -> t, symbolic.
Octagon O_t(X, Z, e), even t: h(e1), h(e2) <= X;  h(-e1), h(-e2) <= X - 1 + e;  h(+-(1,1)), h(+-(1,-1)) <= X + Z.
odd t: e1 <-> -e1, e2 <-> -e2.  A level-1 single-variable letter maps y -> g y + (a, b) (scalar g), so
  h'(u) <= g h(u) + (a,b).u (g >= 0), |g| h(-u) + (a,b).u (g < 0).  Containment O' <= bound in all 8 normals suffices.
Target: X' = (n+1)X + n[t odd], Z' = (n+1)Z + n[t even], e' = (n+1)e (t even), e' = max(0, (n+1)e - 2n) (t odd: two cases)."""
import sys, pickle, sympy as sp
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_l1class as A
n,W=sp.symbols("n W")
a,zb,e,pp,tau=sp.symbols("a zb e pp tau",nonnegative=True); VV=(a,zb,e,pp,tau)
U_=A.L1[:3]
MAPS=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==1:
        f=sp.sympify(Lt.get((U_[0],U_[0]),0)); g=sp.sympify(Lt.get((U_[1],U_[1]),0))
        aa=sp.sympify(Lt.get((U_[0],U_[1]),0)); bb=sp.sympify(Lt.get((U_[0],U_[2]),0))
        assert sp.simplify(sp.sympify(Lt.get((U_[2],U_[2]),0))-g)==0 and sp.sympify(Lt.get((U_[1],U_[2]),0))==0
        MAPS.append((sp.simplify(g/f),sp.simplify(aa/f),sp.simplify(bb/f)))
MAPS=list(dict.fromkeys(MAPS)); print(len(MAPS),"distinct U maps:",MAPS)
NORM=[(1,0),(0,1),(-1,0),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1)]
def bnd(u,par,X,Z,e):
    if u[0]*u[1]!=0: return X+Z
    pos=(u[0]+u[1])>0
    big = pos if par==0 else (not pos)
    return X if big else X-1+e
def nonneg(ex):
    ex=sp.together(sp.expand(ex)); num,den=sp.fraction(ex); num=sp.expand(num)
    if num==0: return True
    sd=sp.expand(den).subs({v:1 for v in VV}); num=num if sd>0 else -num
    return all(co>=0 for co in sp.Poly(num,*VV).coeffs())
nv=1+pp; Z=1+zb; X=Z+1+a
fails=[]
for par in (0,1):                 # parity of t-1; target parity 1-par
    tpar=1-par
    Xp=(nv+1)*X+nv*tpar; Zp=(nv+1)*Z+nv*(1-tpar)
    # 0 <= e <= Z/(2n_t): from e <= pr(1,t-1) n0^2/(W-n0+1), n0 pr <= Z, n0 <= Z, W - n0 + 1 > (n_t+1)(X+Z)
    Z0=1+zb; Zc=4*nv**2/(nv+1)+zb       # case (ii) needs 2n/(n+1) <= Z/(2n), i.e. Z >= 4n^2/(n+1)
    if tpar==0: cases=[("even",Z0,lambda Z:(nv+1)*e,lambda Z:Z/(2*nv)*tau/(1+tau))]
    else: cases=[("odd,e'=(n+1)e-2n",Zc,lambda Z:(nv+1)*e-2*nv,lambda Z:2*nv/(nv+1)+(Z/(2*nv)-2*nv/(nv+1))*tau/(1+tau)),
                 ("odd,e'=0",Z0,lambda Z:0,lambda Z:2*nv/(nv+1)*tau/(1+tau))]
    for name,Z,epf,esf in cases:
        X=Z+1+a; Xp=(nv+1)*X+nv*tpar; Zp=(nv+1)*Z+nv*(1-tpar); ep=epf(Z); esub=esf(Z)
        for (g,aa,bb) in MAPS:
            g=g.subs(n,nv); aa=aa.subs(n,nv); bb=bb.subs(n,nv)
            for u in NORM:
                vu=aa*u[0]+bb*u[1]
                if g==0: lhs=vu
                elif nonneg(g): lhs=g*bnd(u,par,X,Z,e)+vu
                else: lhs=-g*bnd((-u[0],-u[1]),par,X,Z,e)+vu
                ex=(bnd(u,tpar,Xp,Zp,ep)-lhs).subs(e,esub)
                if not nonneg(ex): fails.append((par,name,(g,aa,bb),u,sp.factor(ex)))
print("failures:",len(fails))
for f in fails[:20]: print(f)
