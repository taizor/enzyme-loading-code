"""Symbolic checks of the steps that Lemmas 164 and 167(b) prove by hand.
Lemma 164: (a) Z+1 <= X <= 3Z-1 preserved; even step X' <= 3Z' - 4n - 1; (b) suffix (M, S) recursion; (c) g = 3Z - X - 1:
  g' = (n+1)g (odd), (n+1)g + 4n (even), g0 = 2(n0-1), and g >= 2(n0-1)P (+4 after an even t >= 2) preserved; n0 P <= Z preserved.
Lemma 167(b): entry D = y' + W e1 with y' in O_t; carrier (C0 letters, exact K blocks) D' = (W-g)D + c(alpha, beta), c' = -c:
  D1 >= A, |D2| <= rho D1  =>  D1' >= A', |D2'| <= rho' D1'  (A = W - X - e, rho = (X+e)/A, primes at tier t), using
  W >= X' + 2Z' + 2 and the three e-cases of Lemma 167(a)."""
import sys, pickle, sympy as sp
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_l1class as A
a,zb,x0,pp,u,w,tau,dd,M,S,s0,PP=sp.symbols("a zb x0 pp u w tau dd M S s0 PP",nonnegative=True)
def nonneg(ex,vs):
    ex=sp.together(sp.expand(ex)); num,den=sp.fraction(ex); num=sp.expand(num)
    if num==0: return True
    sd=sp.expand(den).subs({v:1 for v in vs}); num=num if sd>0 else -num
    return all(c>=0 for c in sp.Poly(num,*vs).coeffs())
ok=True; nn=1+pp
# Lemma 164(a): Z = 1+zb, X = Z+1+a with a <= 2Z-2 written as Z = 1 + a/2 + zb
Z=1+a/2+zb; X=Z+1+a; V=(a,zb,pp)
for par,(Xp,Zp) in (("odd",((nn+1)*X+nn,(nn+1)*Z)),("even",((nn+1)*X,(nn+1)*Z+nn))):
    r=[nonneg(Xp-Zp-1,V), nonneg(3*Zp-1-Xp,V)]
    if par=="even": r.append(nonneg(3*Zp-4*nn-1-Xp,V))
    print("164(a)",par,r); ok&=all(r)
# Lemma 164(b): X = Xj M + S, Z = Zj M + (M-1-S), 0 <= S <= M-1 -> next tier
Xj,Zj=sp.symbols("Xj Zj")
for par in ("odd","even"):
    Mv=1+M; Sv=S; R=Mv-1-Sv   # S in [0, M]: S = s, M-1-S = r -> use r
    r_=sp.Symbol("r",nonnegative=True); Mv=1+S+r_
    Xc=Xj*Mv+S; Zc=Zj*Mv+r_
    if par=="odd": Xp,Zp,Mp=(nn+1)*Xc+nn,(nn+1)*Zc,(nn+1)*Mv
    else: Xp,Zp,Mp=(nn+1)*Xc,(nn+1)*Zc+nn,(nn+1)*Mv
    Sp=sp.expand(Xp-Xj*Mp); Rp=sp.expand(Zp-Zj*Mp)
    r=[nonneg(Sp,(S,r_,pp)), nonneg(Rp,(S,r_,pp)), sp.expand(Sp+Rp-(Mp-1))==0]
    print("164(b)",par,r); ok&=all(r)
# Lemma 164(c): g = 3Z - X - 1, g0 = 2(n0-1); g' = (n+1)g (odd), (n+1)g + 4n (even)
g=3*Z-X-1
for par,(Xp,Zp) in (("odd",((nn+1)*X+nn,(nn+1)*Z)),("even",((nn+1)*X,(nn+1)*Z+nn))):
    gp=3*Zp-Xp-1
    rec=sp.expand(gp-((nn+1)*g if par=="odd" else (nn+1)*g+4*nn))==0
    G0=sp.Symbol("G0",nonnegative=True); res=[]
    for k_,kp in (((0,0),(4,4)) if par=="odd" else ((0,4),(4,4))):
        gg=2*x0*PP+k_+G0; gnew=(nn+1)*gg if par=="odd" else (nn+1)*gg+4*nn
        res.append(nonneg(gnew-(2*x0*PP*(nn+1)+kp),(x0,PP,G0,pp)))
    Zv=sp.Symbol("Zv",nonnegative=True); n0=1+x0
    Znew=(nn+1)*(n0*PP+Zv) if par=="odd" else (nn+1)*(n0*PP+Zv)+nn
    res.append(nonneg(Znew-n0*PP*(nn+1),(x0,PP,Zv,pp)))
    print("164(c)",par,"recursion",rec,res); ok&=rec and all(res)
x0s=sp.Symbol("x0s"); print("164(c) base g0 = 3 n0 - (n0+1) - 1 = 2(n0-1):", sp.expand(3*(1+x0)-(2+x0)-1-2*x0)==0)
# Lemma 167(b): carrier step with the exact C0 K blocks
C0=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==1 and vb[0][0]=="C0":
        L1=A.L1; n,W=sp.symbols("n W")
        K=[[sp.sympify(Lt.get((L1[3+i],L1[3+j]),0)) for j in range(3)] for i in range(3)]
        UK=[[sp.sympify(Lt.get((L1[i],L1[3+j]),0)) for j in range(3)] for i in range(3)]
        assert all(x==0 for r in UK for x in r)
        assert K[0][0]==-1 and K[1][0]==0 and K[2][0]==0 and K[1][2]==0 and K[2][1]==0 and sp.simplify(K[1][1]-K[2][2])==0
        C0.append((K[1][1],K[0][1],K[0][2]))
print("C0 carriers (W-g, alpha, beta):",C0)
n,W=sp.symbols("n W")
# Abstract form: p = X+e at tier t-1, p' = X'+e' = p + n + delta (delta >= 0; Lemma 167(a): X'+e' - X - e >= n),
# A' = W - p' >= n + 3 + zeta (W >= X'+2Z'+2, e' <= Z'/2, Z' >= n+1), A = W - p; D1 = A(1+dd), D2 = +-p(1+dd).
p_,de,ze=sp.symbols("p_ de ze",nonnegative=True); vs=(p_,de,ze,pp,dd)
pn=p_+nn+de; An=nn+3+ze; Wv=pn+An; Ao=Wv-p_
for (Wg,al,be) in C0:
    Wg=Wg.subs({n:nn,W:Wv}); al=al.subs(n,nn); be=be.subs(n,nn)
    for cs in (1,-1):
        for d2s in (1,-1):
            D1=Ao*(1+dd); D2=d2s*p_*(1+dd)
            D1n=Wg*D1+cs*al; D2n=Wg*D2+cs*be
            r=[nonneg(D1n-An,vs), nonneg(pn*D1n-An*D2n,vs), nonneg(pn*D1n+An*D2n,vs)]
            if not all(r): print("167(b) carrier FAIL",(Wg,al,be),cs,d2s,r); ok=False
print("167(b) carrier step checked for", len(C0), "carriers")
# Lemma 167(a) consequence used above: X'+e' - X - e >= n in the three e-cases
for name in ("even","odd-ii","odd-0"):
    if name=="odd-ii": Zt=4*nn**2/(nn+1)+zb; X=Zt+1+a; e=2*nn/(nn+1)+(Zt/(2*nn)-2*nn/(nn+1))*tau/(1+tau); ep=(nn+1)*e-2*nn; Xp=(nn+1)*X+nn
    elif name=="odd-0": Zt=1+zb; X=Zt+1+a; e=2*nn/(nn+1)*tau/(1+tau); ep=0; Xp=(nn+1)*X+nn
    else: Zt=1+zb; X=Zt+1+a; e=Zt/(2*nn)*tau/(1+tau); ep=(nn+1)*e; Xp=(nn+1)*X
    r=nonneg(Xp+ep-X-e-nn,(a,zb,tau,pp)); print("X'+e'-X-e >= n,",name,r); ok&=r
print("ALL HAND STEPS CHECKED:",ok)
