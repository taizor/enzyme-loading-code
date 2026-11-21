"""Short paths of Proposition 73, word by word, exactly (python-flint): every connected word of a closed path with T = 2, 3
tiers and of an open-start path with T = 2, 3 tiers (both start types: two-variable OPEN1 and three-variable OPEN2).
Words: start row (closed: FIRST1/FIRST2 from INIT in GF; open: OPEN1/OPEN2 from the level-0 state in GM), middle letters
(MID11, MID12 in GM; MID22 in GM; EMPTY = every 0-variable letter L2 -> L1), last generators GEN (level 1), GEN2 (level 2)
-- the same alphabet as ksp_mitm.py.  Threshold: closed T = 2: W* = max(a, r) with r > b (Theorem 38); closed T = 3:
W* >= beta_i - 1 for the forms of A.all_forms (beta >= delta); open: forms of the extended path (1+n', n0, ..) at n' = 1
(beta >= delta and beta nondecreasing in n', asserted).  Each nonzero value must have nonnegative coefficients after
n_t = 1 + a_t and W = (one candidate lower bound) + w.  Usage: ksp_short.py closed|open T"""
import sys, pickle, itertools, sympy as sp, flint
typ, T = sys.argv[1], int(sys.argv[2]); sys.argv=["x","4","1"]
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
n,Ws=sp.symbols("n W"); npr=sp.Symbol("npr",nonnegative=True)
GM=B.GM; GF=set(pickle.load(open("ksp_tgens_first.pkl","rb"))); LET=A.LET; Zs=(0,0,0,0,0,0)
names=["a%d"%t for t in range(T)]+["w","WW"]
ctx=flint.fmpq_mpoly_ctx.get(tuple(names),"lex"); G=ctx.gens(); gw,gW=G[T],G[T+1]
SA=[sp.Symbol(x) for x in names]; zero=ctx.from_dict({})
def tofl(ex):
    ex=sp.expand(ex)
    if ex==0: return zero
    P=sp.Poly(ex,*SA)
    return ctx.from_dict({tuple(int(e) for e in m):flint.fmpq(int(sp.Rational(c).p),int(sp.Rational(c).q)) for m,c in P.terms()})
def sub(e,t): return sp.sympify(e).subs({n:1+SA[t],Ws:SA[T+1]})
def mat(Lt,Sin,Sout,t): return [[tofl(sub(Lt.get((si,so),0),t)) for so in Sout] for si in Sin]
L1,L2=A.L1,B.L2
if typ=="closed":
    S1=[[tofl(sub(Lt.get((TL.INIT,so),0),0)) for so in L1] for k,(Lt,(vb,ch)) in enumerate(LET["first"]) if len(vb)==1 and k in GF]
    S2=[[tofl(sub(Lt.get((TL.INIT,so),0),0)) for so in L2] for k,(Lt,(vb,ch)) in enumerate(LET["first"]) if len(vb)==2 and k in GF]
else:
    S1=[[tofl(sub(Lt.get((Zs,so),0),0)) for so in L1] for k,(Lt,(vb,ch)) in enumerate(LET["mid"]) if len(vb)==2 and k in GM]
    S2=[[tofl(sub(Lt.get((Zs,so),0),0)) for so in L2] for k,(Lt,(vb,ch)) in enumerate(LET["mid"]) if len(vb)==3 and k in GM]
def vm(v,M):
    return [sum((v[i]*M[i][j] for i in range(9) if not v[i].is_zero() and not M[i][j].is_zero()),zero) for j in range(9)]
def dedup(V):
    d={}
    for v in V:
        if all(x.is_zero() for x in v): continue
        d[tuple(str(x) for x in v)]=v
    return list(d.values())
V1,V2=dedup(S1),dedup(S2)
for t in range(1,T-1):
    M11=[mat(Lt,L1,L1,t) for k,(Lt,(vb,ch)) in enumerate(LET["mid"]) if len(vb)==1 and k in GM]
    M12=[mat(Lt,L1,L2,t) for k,(Lt,(vb,ch)) in enumerate(LET["mid"]) if len(vb)==2 and k in GM]
    M22=[mat(Lt,L2,L2,t) for k,(Lt,(vb,ch)) in enumerate(LET["mid"]) if len(vb)==1 and k in GM]
    ME=[mat(Lt,L2,L1,t) for Lt,(vb,ch) in LET["mid"] if len(vb)==0]
    V1,V2=dedup([vm(v,M) for v in V1 for M in M11]+[vm(v,M) for v in V2 for M in ME]),dedup([vm(v,M) for v in V2 for M in M22]+[vm(v,M) for v in V1 for M in M12])
def gens(GL,ST,SS):
    out=[]
    for c in GL:
        d={SS.index(ST[j]):e for j,e in c.items()}
        out.append([tofl(sub(d.get(i,0),T-1)) for i in range(9)])
    return out
R1,R2=gens(A.GEN,A.ST1,L1),gens(B.GEN2,B.ST2,L2)
print(typ,"T =",T,": left vectors",len(V1),len(V2),"generators",len(R1),len(R2),flush=True)
# lower bounds for W
nsym=[1+SA[t] for t in range(T)]
cands=[]
Wsym=SA[T+1]; QS=[]
if typ=="closed" and T==2:
    n0,n1=nsym; a=n1*(n0+2)-1; b=n0*(n1+2)-2; cands=[a,b,(a+b)/2]
    QS=[Wsym**2-b*Wsym-(2*n0*(n1+1)-1)]          # q(W) >= 0 for W >= W* (Theorem 38)
else:
    base=nsym if typ=="closed" else [1+npr]+nsym
    F=A.all_forms(base)
    Bs=[]
    for be,de in F:
        be=sp.expand(be); de=sp.expand(de); vs=[s for s in SA[:T]]+([npr] if typ=="open" else [])
        assert be-de==0 or all(c>=0 for c in sp.Poly(be-de,*vs).coeffs()), ("beta<delta",be,de)
        if typ=="open":
            db=sp.diff(be,npr); assert db==0 or all(c>=0 for c in sp.Poly(db,*vs).coeffs()), "beta decreasing in n'"
        Bs.append(sp.expand(be.subs(npr,0))-1)
        if typ=="closed": QS.append(sp.expand((Wsym+1)**2-be*(Wsym+2)+de))   # Q_i(W) >= 0 for W >= W*
    cands=list(Bs)+[(Bs[i]+Bs[k])/2 for i in range(len(Bs)) for k in range(i+1,len(Bs))]
    for i in range(len(Bs)):
        for k in range(len(Bs)):
            if i!=k: cands+= [(3*Bs[i]+Bs[k])/4]
WV=[tofl(cd)+gw for cd in cands]
QF=[tofl(Qe) for Qe in QS]
MULTS=[ctx.from_dict({(0,)*(T+2):flint.fmpq(1)}), gW+1, gW]
bad=[];cnt=0;used={}
for V,R in ((V1,R1),(V2,R2)):
    for v in V:
        for r in R:
            val=sum((v[i]*r[i] for i in range(9) if not v[i].is_zero() and not r[i].is_zero()),zero)
            if val.is_zero(): continue
            cnt+=1; ok=False
            for k,Wv in enumerate(WV):
                if all(c>=0 for c in val.compose(*G[:T],gw,Wv).coeffs()): ok=True; used[k]=used.get(k,0)+1; break
            if not ok:
                for Qf in QF:
                    for mu in MULTS:
                        for k,Wv in enumerate(WV):
                            if all(c>=0 for c in (val-mu*Qf).compose(*G[:T],gw,Wv).coeffs()): ok=True; used["Q"]=used.get("Q",0)+1; break
                        if ok: break
                    if ok: break
            if not ok: bad.append(str(val))
print(typ,"T =",T,": nonzero values",cnt,"failures",len(bad),"bounds used",used,flush=True)
for b in bad[:5]: print("  ",b[:300])
