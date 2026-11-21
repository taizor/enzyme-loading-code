"""(iii): K rows (C0 x C1 letters) and P rows (C0 x FC) of the open two-variable starts: c = f > 0 and
e = D1 - |D2| >= 1 (P: Q2 - |Q1| >= 1) for W >= 3 n0 - 1 (W = 3n0 - 1 + w)."""
import sys, pickle, sympy as sp
sys.argv=["x","4","1"]
import ksp_l1class as A
n,W=sp.symbols("n W"); a,w=sp.symbols("a w",nonnegative=True)
GM=set(pickle.load(open("ksp_tgens_mid.pkl","rb"))); Z0=(0,0,0,0,0,0); bad=[]; cnt=0
def nn(e):
    e=sp.together(sp.expand(e)); num,den=sp.fraction(e)
    P=lambda p:[c for c in sp.Poly(sp.expand(p),a,w).coeffs()] if sp.expand(p)!=0 else [0]
    return (all(c>=0 for c in P(num)) and all(c>=0 for c in P(den))) or (all(c<=0 for c in P(num)) and all(c<=0 for c in P(den)))
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)!=2 or k not in GM: continue
    v=[sp.sympify(Lt.get((Z0,st),0)).subs({n:1+a,W:3*(1+a)-1+w}) for st in A.L1]
    for (c,lead,oth) in ((v[3],v[4],v[5]),(v[6],v[8],v[7])):
        if c==0 and lead==0 and oth==0: continue
        cnt+=1
        ok=nn(c) and nn(v[0]) and nn(sp.simplify(c-v[0])) and nn(sp.simplify(sp.simplify(sp.simplify(sp.simplify(lead/c)-1)-oth/c))) and nn(sp.simplify(lead/c-1+oth/c))
        if not ok: bad.append(k)
print("open K/P start rows:",cnt,"failures:",bad)
