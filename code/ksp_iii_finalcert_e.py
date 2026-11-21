"""All-T certificate (with the open overshoot: Xh' = (nj+1)(X_{j-1} + e) + nj, e (W - zz + 1) <= (g/2)^2 + g + zz, g = 3zz - x - 1) for the final step of (iii) with a rise, given the side-free bounds
sigma <= Xh(W+1)/(W+1-Xh), eps <= Xh/(W+1-Xh) (inputs to be proved separately).
Condition per lead row (gt, gp, gk): gt - eps*gp - gk*((sigma+1)M - 1) >= 0, equivalently
  P := D*(gt - gk*(M-1)) - Xh*(gp + gk*M*(W+1)) >= 0,  D := W+1-Xh > 0.
Variables (all >= 0): a, b (prefix: x = zz+1+a, zz = 1+a/2+b, i.e. zz+1 <= x <= 3zz-1),
p (nj = 1+p), q (c = n_L = 1+q), s, r (suffix), w (W above the lower bound used)."""
import sympy as sp
a,b,p,q,s,r,w=sp.symbols('a b p q s r w',nonnegative=True)
V=(a,b,p,q,s,r,w)
nj=1+p; c=1+q
def nonneg(e):
    e=sp.expand(e)
    if e==0: return True
    P=sp.Poly(e,*V); return all(co>=0 for co in P.coeffs())
# lead rows (gt, |gp|, |gk|) of the last generators: KU parts (g0, g1, g2) and mirrored PU parts (g4, g3, g5), read from
# GEN2 (referee D found that the earlier hand-typed list of 8 rows missed (W-c+1, 1, c)).
import sys as _sys; _sv=_sys.argv[:]; _sys.argv=["x","4","1"]
import ksp_l12class as _B
_sys.argv=_sv
_n,_W,_c=sp.symbols("n W c")
_R=set()
for _col in _B.GEN2:
    _v=[0]*9
    for _st,_e in _col.items(): _v[_B.L2.index(_B.ST2[_st])]=sp.expand(sp.sympify(_e).subs(_n,_c))
    for _gt,_gp,_gk in ((_v[0],_v[1],_v[2]),(_v[4],_v[3],_v[5])):
        if _gt==0 and _gp==0 and _gk==0: continue
        _sg=lambda e: e if sp.Poly(e,_c,_W).coeffs()[0]>0 else -e
        _R.add((_gt,_sg(_gp) if _gp!=0 else 0,_sg(_gk) if _gk!=0 else 0))
ROWLIST=sorted(_R,key=str)
print("ROWS", ROWLIST)
rows=lambda c,W:[tuple(sp.sympify(x).subs({_c:c,_W:W}) for x in r) for r in ROWLIST]
print("distinct lead rows:",len(ROWLIST),ROWLIST)
bad=[]
LAMS=[sp.Rational(3,4),sp.Rational(1,2),sp.Integer(1),sp.Integer(0),sp.Rational(1,4),sp.Rational(7,8),sp.Rational(15,16)]
used={}
for jodd in (0,1):
 for Mone in (True,False):
  # prefix tier j-1: x <= 3zz-1 always; for j odd with M=1 (j = L-1 >= 3) tier j-1 is even >= 2, so x <= 3zz-5 (we use x <= 3zz-3)
  zz=(3 if (Mone and jodd) else 1)+a/2+b; x=zz+1+a
  Xj=(nj+1)*x+nj*jodd; Zj=(nj+1)*zz+nj*(1-jodd)
  g=3*zz-x-1
  # open overshoot: e_{j-1} (W - zz + 1) <= Q.  General: Q = (g/2)^2 + g + zz.  j-1 even >= 2 (used for j odd, M = 1):
  # g >= 2(n0-1)P1 + 5, P1 >= 4, P1 n0 <= zz, so P1 n0^2 <= b^2/4 + 2b + zz with g = 4 + 2b.
  Q=(b**2/4+2*b+zz) if (Mone and jodd) else (g/2)**2+g+zz
  for Mcase in ((True,) if Mone else ("R>=1","R=0")):
    if Mone: M=1; S=0; R=0
    elif Mcase=="R>=1": M=2+s+r; S=s; R=1+r
    else: M=2+s; S=1+s; R=0            # S = M-1 (occurs for j = L-2, L-1 odd; referee D)
    Xt=Xj*M+S; Zt=Zj*M+R; Pi=(Xt+Zt+1)/2
    for par in ((jodd,) if Mone else (0,1)):
      b0=(c+1)*Xt+Pi+Zt if par else (c+1)*(Pi+Zt)+Xt
      B1=b0-2; B2=c*(Xt+2*Zt+1)+1
      for ri in range(len(ROWLIST)):
        for lam in LAMS:
          W=lam*B1+(1-lam)*B2+w
          gt,gp,gk=rows(c,W)[ri]
          Ep=W-zz+1
          XhE=((nj+1)*x+nj)*Ep+(nj+1)*Q          # Xh' * Ep
          DE=(W+1)*Ep-XhE                         # D * Ep
          P=DE*(gt-gk*(M-1))-XhE*(gp+gk*M*(W+1))  # P * Ep
          if nonneg(Ep-1) and nonneg(DE-XhE) and nonneg(gt-gk*(M-1)) and nonneg(P): used[(jodd,Mone,Mcase,par,ri)]=lam; break
        else: bad.append((jodd,Mone,Mcase,par,ri,ROWLIST[ri]))
print("cases:",len(used),"failing:",bad)
for k,v in sorted(used.items()): print(k,v)
