"""Open start of length T = 2 with a two-variable first letter (no rise is possible): exact values v.G, v an open start on
n0, G a level-1 last generator (A.GEN) on n1.  W* (n', n0, n1) >= beta_i(n', n0, n1) - 1 for the rule forms (beta >= delta),
and beta_i is nondecreasing in n' (checked), so W >= max(beta_0, beta_1)(1, n0, n1) - 1 + w covers every n' >= 1."""
import sys, pickle, sympy as sp, flint
sys.argv=["x","4","1"]
import ksp_l1class as A, ksp_rule as KR
n,Ws=sp.symbols("n W"); a0,a1,w,WW,npr=sp.symbols("a0 a1 w WW npr",nonnegative=True)
GM=set(pickle.load(open("ksp_tgens_mid.pkl","rb")))
F=KR.rule_forms([1+npr,1+a0,1+a1])
for be,de in F:
    be=sp.expand(be); de=sp.expand(de)
    print("beta",sp.factor(be),"delta",sp.factor(de),"| beta-delta >= 0:",all(c>=0 for c in sp.Poly(be-de,npr,a0,a1).coeffs()),
          "| d beta/d n' >= 0:",all(c>=0 for c in sp.Poly(sp.diff(be,npr),npr,a0,a1).coeffs()) if sp.diff(be,npr)!=0 else True)
B=[sp.expand(be.subs(npr,0)) for be,de in F]
ctx=flint.fmpq_mpoly_ctx.get(("a0","a1","w","WW"),"lex"); g_a0,g_a1,g_w,g_W=ctx.gens(); SV=(a0,a1,w,WW)
def tofl(ex):
    ex=sp.expand(ex)
    if ex==0: return ctx.from_dict({})
    P=sp.Poly(ex,*SV)
    return ctx.from_dict({tuple(int(e) for e in m):flint.fmpq(int(sp.Rational(c).p),int(sp.Rational(c).q)) for m,c in P.terms()})
Zs=(0,0,0,0,0,0)
STARTS=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==2 and k in GM:
        v=[tofl(sp.sympify(Lt.get((Zs,st),0)).subs({n:1+a0,Ws:WW})) for st in A.L1]
        if any(not x.is_zero() for x in v): STARTS.append(v)
GENS=[]
for c in A.GEN:
    d={A.L1.index(A.ST1[j]):sp.sympify(e) for j,e in c.items()}
    GENS.append([tofl(sp.sympify(d.get(i,0)).subs({n:1+a1,Ws:WW})) for i in range(9)])
print(len(STARTS),"nonzero starts",len(GENS),"level-1 last generators")
zero=ctx.from_dict({})
Wvs=[tofl(Bi-1+w) for Bi in B]
bad=[];cnt=0
for si,v in enumerate(STARTS):
    for gi,g in enumerate(GENS):
        val=sum((v[i]*g[i] for i in range(9) if not v[i].is_zero() and not g[i].is_zero()),zero)
        if val.is_zero(): continue
        cnt+=1
        if not any(all(c>=0 for c in val.compose(g_a0,g_a1,g_w,Wv).coeffs()) for Wv in Wvs): bad.append((si,gi,str(val)))
print("nonzero values:",cnt,"failures:",len(bad))
for b in bad[:10]: print(b)
