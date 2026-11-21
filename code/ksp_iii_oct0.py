"""Octagon lemma, base t = 0, symbolic: every open two-variable start (letters k in GM, from the 0-variable state) has
U ratio y0 in O_0(X0 = n0+1, Z0 = n0, e0 = n0^2/(W-n0+1)), and a live K row (P row mirrored) with c/f = +-1,
D1/f >= W - X0 - e0, |D2| <= (X0+e0)/(W-X0-e0) D1 (i.e. (X0+e0) D1 - (W-X0-e0)|D2| >= 0).  W >= 6n0 + 5 (j >= 1 needs a
tier 1 <= L-1: W >= X_1 + 2Z_1 + 2 >= 6n0 + 5).  Variables n0 = 1 + a, W = 6n0 + 5 + w."""
import sys, pickle, sympy as sp
sys.argv=["x","4","1"]
import ksp_l1class as A
n,W=sp.symbols("n W"); a,w=sp.symbols("a w",nonnegative=True)
GM=set(pickle.load(open("ksp_tgens_mid.pkl","rb")))
N0=1+a; WW=6*N0+5+w
X0=N0+1; Z0=N0; E0=N0**2/(WW-N0+1)
def nonneg(ex):
    ex=sp.together(sp.expand(ex)); num,den=sp.fraction(ex); num=sp.expand(num)
    if num==0: return True
    sd=sp.expand(den).subs({a:1,w:1}); num=num if sd>0 else -num
    return all(co>=0 for co in sp.Poly(num,a,w).coeffs())
Zs=(0,0,0,0,0,0); U=A.L1[:3]; K=A.L1[3:6]; P=A.L1[6:9]
bad=[]; cnt=0; alive=0
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if not(len(vb)==2 and k in GM): continue
    g=lambda st: sp.sympify(Lt.get((Zs,st),0)).subs({n:N0,W:WW})
    f=g(U[0])
    if f==0:
        if any(g(s)!=0 for s in A.L1): bad.append((k,"f=0 but row nonzero"))
        continue
    cnt+=1
    y1,y2=g(U[1])/f,g(U[2])/f
    conds=[("e1",X0-y1),("e2",X0-y2),("-e1",X0-1+E0+y1),("-e2",X0-1+E0+y2)]
    for s1 in (1,-1):
        for s2 in (1,-1): conds.append(("diag",X0+Z0-s1*y1-s2*y2))
    for nm,(ic,i1,i2) in (("K",(K[0],K[1],K[2])),("P",(P[0],P[2],P[1]))):
        c,d1,d2=g(ic)/f,g(i1)/f,g(i2)/f
        if c==0 and d1==0 and d2==0: continue
        alive+=1
        conds+= [(nm+" |c|=1",1-c**2 if True else 0),(nm+" |c|=1b",c**2-1),(nm+" d1",d1-(WW-X0-E0)),
                 (nm+" rho+",(X0+E0)*d1-(WW-X0-E0)*d2),(nm+" rho-",(X0+E0)*d1+(WW-X0-E0)*d2)]
    for nm,ex in conds:
        if not nonneg(ex): bad.append((k,vb,nm,sp.factor(ex)))
print("open starts with f != 0:",cnt,"live rows:",alive,"failures:",len(bad))
for b in bad[:20]: print(b)
