"""(iii) no rise, exact certificates for (R1) y0 in conv H'_1 and (R2) y0 in conv D'_1 (dead open starts):
for each open two-variable letter, a triangle (or segment / point) of points of H'_1 (resp. D'_1), symbolic in n' = 1+b,
n0 = 1+a, W = 2n0 - 1 + w, found by LP at sample points and verified by barycentric weights with nonnegative coefficients."""
import sys, pickle, itertools, numpy as np, sympy as sp
sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_l1class as A, ksp_tletters as TL
from scipy.optimize import linprog
n,W=sp.symbols("n W"); a,b,w=sp.symbols("a b w",nonnegative=True)
NP,N0,WW=1+b,1+a,2*(1+a)-1+w
GM=set(pickle.load(open("ksp_tgens_mid.pkl","rb"))); GF=set(pickle.load(open("ksp_tgens_first.pkl","rb")))
U_=A.L1[:3]
def ratio(Lt,src):
    f=sp.sympify(Lt.get((src,U_[0]),0)); return (sp.sympify(Lt.get((src,U_[1]),0))/f, sp.sympify(Lt.get((src,U_[2]),0))/f) if f!=0 else None
# H_0(n') points (all single-variable first letters), D_0(n') (first X letters), symbolic in n'
H0s=[];D0s=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["first"]):
    if len(vb)==1:
        r=ratio(Lt,TL.INIT)
        if r is None: continue
        r=tuple(sp.simplify(x.subs(n,NP)) for x in r)
        H0s.append(r)
        if vb[0][0]=="X": D0s.append(r)
H0s=list(dict.fromkeys(H0s)); D0s=list(dict.fromkeys(D0s))
MAPS=[];XMAPS=[];C0MAPS=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==1:
        g=sp.sympify(Lt.get((U_[1],U_[1]),0)); f=sp.sympify(Lt.get((U_[0],U_[0]),0))
        aa=sp.sympify(Lt.get((U_[0],U_[1]),0)); bb=sp.sympify(Lt.get((U_[0],U_[2]),0))
        mp=(sp.simplify((g/f).subs(n,N0)),sp.simplify((aa/f).subs(n,N0)),sp.simplify((bb/f).subs(n,N0)))
        MAPS.append(mp)
        if vb[0][0]=="X": XMAPS.append(mp)
        if vb[0][0]=="C0": C0MAPS.append(mp)
MAPS=list(dict.fromkeys(MAPS))
def img(maps,pts): return list(dict.fromkeys([(sp.expand(g*y[0]+aa),sp.expand(g*y[1]+bb)) for g,aa,bb in maps for y in pts]))
H1=img(MAPS,H0s); D1=list(dict.fromkeys(img(XMAPS,H0s)+img(C0MAPS,D0s)))
OPEN=[]
Z0=(0,0,0,0,0,0)
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==2 and k in GM:
        r=ratio(Lt,Z0)
        if r is None: continue
        dead=all(sp.sympify(Lt.get((Z0,st),0))==0 for st in A.L1[3:])
        OPEN.append((k,tuple(sp.simplify(x.subs({n:N0,W:WW})) for x in r),dead))
def nn(e):
    e=sp.together(sp.expand(e)); num,den=sp.fraction(e)
    sg=lambda p:(1 if all(c>=0 for c in sp.Poly(sp.expand(p),a,b,w).coeffs()) else (-1 if all(c<=0 for c in sp.Poly(sp.expand(p),a,b,w).coeffs()) else 0)) if sp.expand(p)!=0 else 2
    s1,s2=sg(num),sg(den); return s1==2 or (s1!=0 and s2!=0 and s1*s2==1)
def certify(y,P):
    smps=[{a:2,b:1,w:40},{a:0,b:0,w:0},{a:5,b:3,w:3},{a:0,b:9,w:100},{a:30,b:0,w:1},{a:0,b:0,w:1000},{a:9,b:20,w:0}]
    Pn=[np.array([[float(x.subs(sm)) for x in p] for p in P]) for sm in smps]
    yn=[np.array([float(x.subs(sm)) for x in y]) for sm in smps]
    # candidates: points within the nearest 18 at the first sample, plus exact matches
    d=np.linalg.norm(Pn[0]-yn[0],axis=1); cand=list(np.argsort(d)[:18])
    def numok(sub):
        for k in range(len(smps)):
            Q=Pn[k][list(sub)]
            if len(sub)==1:
                if np.abs(Q[0]-yn[k]).max()>1e-9*(1+np.abs(yn[k]).max()): return False
                continue
            Aeq=np.vstack([Q.T,np.ones(len(sub))]); lam,res,rk,_=np.linalg.lstsq(Aeq,np.r_[yn[k],1],rcond=None)
            if np.abs(Aeq@lam-np.r_[yn[k],1]).max()>1e-7*(1+np.abs(yn[k]).max()) or lam.min()<-1e-9: return False
        return True
    for sz in (1,2,3):
        for sub in itertools.combinations(cand,sz):
            if not numok(sub): continue
            pts=[P[i] for i in sub]; lam=sp.symbols(f"l0:{sz}")
            eqs=[sum(lam[i]*pts[i][0] for i in range(sz))-y[0],sum(lam[i]*pts[i][1] for i in range(sz))-y[1],sum(lam)-1]
            sol=sp.solve(eqs,lam,dict=True)
            if not sol or len(sol[0])<sz: 
                if sz==1 and all(sp.simplify(pts[0][i]-y[i])==0 for i in (0,1)): return sub
                continue
            if all(nn(sol[0][l]) for l in lam): return sub
    return None
bad=[]
for k,y,dead in OPEN:
    if certify(y,H1) is None: bad.append((k,"R1"))
    if dead and certify(y,D1) is None: bad.append((k,"R2"))
print(f"{len(OPEN)} open letters, |H'_1| = {len(H1)}, |D'_1| = {len(D1)};  uncertified: {bad}")
# the four letters 130, 132, 172, 174: y0 = P0 + eps (P1 - P0), eps = n0/(W - n0 + 1) in (0, 1] for W >= 2n0 - 1;
# certify both endpoints (W-free) in conv H'_1, which gives y0 in conv H'_1.
eps=sp.Symbol("eps")
rest=[]
for k,y,dead in OPEN:
    if (k,"R1") not in bad: continue
    Wexpr=sp.solve(sp.Eq(eps,N0/(sp.Symbol("Wv")-N0+1)),sp.Symbol("Wv"))[0]
    yy=[sp.simplify(sp.together(x.subs(w,Wexpr-(2*N0-1)))) for x in y]
    P0=[sp.simplify(sp.limit(x,eps,0)) for x in yy]; P1=[sp.simplify(x.subs(eps,1)) for x in yy]
    lin=all(sp.simplify(yy[i]-(P0[i]+eps*(P1[i]-P0[i])))==0 for i in (0,1))
    c0=certify(tuple(P0),H1); c1=certify(tuple(P1),H1)
    print(f"letter {k}: y0 = {P0} + eps*({[sp.simplify(P1[i]-P0[i]) for i in (0,1)]}), linear in eps: {lin}; endpoints certified: {c0 is not None}, {c1 is not None}")
    if not (lin and c0 is not None and c1 is not None): rest.append(k)
print("still uncertified:",rest)
# W >= W* > beta_0 - 2 >= 6 n0 - 2 >= 3 n0 - 1  =>  eps <= 1/2: certify the endpoint at eps = 1/2 instead
for k in rest:
    for kk,y,dead in OPEN:
        if kk!=k: continue
        Wexpr=sp.solve(sp.Eq(eps,N0/(sp.Symbol("Wv")-N0+1)),sp.Symbol("Wv"))[0]
        yy=[sp.simplify(sp.together(x.subs(w,Wexpr-(2*N0-1)))) for x in y]
        Ph=tuple(sp.simplify(x.subs(eps,sp.Rational(1,2))) for x in yy)
        print(f"letter {k}: endpoint at eps = 1/2 {Ph} certified: {certify(Ph,H1) is not None}")
