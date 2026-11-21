"""Open start of length T = 3 rising at j = 1 = L-1 (the case left out of Proposition 165): exact values l.G with
l = v R_1 (v an open two-variable start on n0, R_1 a rise letter on n1), G a last generator on c = n2, all in python-flint.
Claim: l.G >= 0 for W >= lam B1 + (1-lam) B2 (some lam in {3/4, 1, 1/2, 0}), B1 = (c+1)X + Pi + Z - 2, B2 = c(X+2Z+1) + 1,
X = X_1, Z = Z_1, Pi = (X+Z+1)/2 (n' = 1 bounds of the extended path; they hold for every n' >= 1).
Variables n0 = 1+a0, n1 = 1+a1, c = 1+q, W = (bound) + w; check: all coefficients >= 0."""
import sys, pickle, sympy as sp, flint
sys.argv=["x","4","1"]
import ksp_l12class as B, ksp_l1class as A
n,Ws=sp.symbols("n W"); a0,a1,q,w,WW=sp.symbols("a0 a1 q w WW")
GM=set(pickle.load(open("ksp_tgens_mid.pkl","rb")))
ctx=flint.fmpq_mpoly_ctx.get(("a0","a1","q","w","WW"),"lex")
g_a0,g_a1,g_q,g_w,g_W=ctx.gens()
SV=(a0,a1,q,w,WW)
def tofl(ex):
    ex=sp.expand(ex)
    if ex==0: return ctx.from_dict({})
    P=sp.Poly(ex,*SV)
    return ctx.from_dict({tuple(int(e) for e in m):flint.fmpq(int(sp.Rational(c).p),int(sp.Rational(c).q)) for m,c in P.terms()})
Zs=(0,0,0,0,0,0)
STARTS=[];RISES=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==2 and k in GM:
        STARTS.append([tofl(sp.sympify(Lt.get((Zs,st),0)).subs({n:1+a0,Ws:WW})) for st in A.L1])
        RISES.append([[tofl(sp.sympify(Lt.get((A.L1[i],B.L2[j]),0)).subs({n:1+a1,Ws:WW})) for j in range(9)] for i in range(9)])
GENS=[]
for cg in B.GEN2:
    d={B.L2.index(B.ST2[j]):sp.sympify(e) for j,e in cg.items()}
    GENS.append([tofl(sp.sympify(d.get(i,0)).subs({n:1+q,Ws:WW})) for i in range(9)])
print(len(STARTS),"starts",len(RISES),"rises",len(GENS),"gens",flush=True)
zero=ctx.from_dict({})
Ls={}
for v in STARTS:
    for R in RISES:
        l=[sum((v[i]*R[i][j] for i in range(9) if not v[i].is_zero() and not R[i][j].is_zero()),zero) for j in range(9)]
        if all(x.is_zero() for x in l): continue
        Ls[tuple(str(x) for x in l)]=l
Ls=list(Ls.values()); print("distinct post-rise vectors:",len(Ls),flush=True)
N0,N1,C=1+g_a0,1+g_a1,1+g_q
import ksp_rule as KR
npr=sp.Symbol('npr',nonnegative=True)
FR=KR.rule_forms([1+npr,1+a0,1+a1,1+q])
for be,de in FR:
    be=sp.expand(be); de=sp.expand(de)
    assert all(c>=0 for c in sp.Poly(be-de,npr,a0,a1,q).coeffs()), "beta < delta"
    assert sp.diff(be,npr)==0 or all(c>=0 for c in sp.Poly(sp.diff(be,npr),npr,a0,a1,q).coeffs()), "beta decreasing in n'"
BS=[tofl(sp.expand(be.subs(npr,0))-1) for be,de in FR]
print("rule forms at n'=1:",[sp.factor(sp.expand(be.subs(npr,0))) for be,de in FR],flush=True)
LAMS=[flint.fmpq(1,2),flint.fmpq(3,4),flint.fmpq(1,4),flint.fmpq(1),flint.fmpq(0)]
WVS=[lam*BS[0]+(1-lam)*BS[k]+g_w for k in range(1,len(BS)) for lam in LAMS]+[b+g_w for b in BS]
def nn(p): return all(c>=0 for c in p.coeffs())
bad=[]; cnt=0; used={}
for li,l in enumerate(Ls):
    for gi,g in enumerate(GENS):
        val=sum((l[i]*g[i] for i in range(9) if not l[i].is_zero() and not g[i].is_zero()),zero)
        if val.is_zero(): continue
        cnt+=1; ok=False
        for k,Wv in enumerate(WVS):
            vk=val.compose(g_a0,g_a1,g_q,g_w,Wv)
            if nn(vk): ok=True; used[k]=used.get(k,0)+1; break
        if not ok: bad.append((li,gi))
    if li%1000==0: print(li,cnt,len(bad),flush=True)
print("nonzero values:",cnt,"failures:",len(bad),"lam used:",used)
pickle.dump([(li,gi,str(sum((Ls[li][i]*GENS[gi][i] for i in range(9)),zero))) for li,gi in bad],open("ksp_iii_T3r_bad.pkl","wb"))
