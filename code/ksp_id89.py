"""Theorem 89(a) identity for every odd T, the steps written in the text, checked symbolically for T = 5, 7, 9, 11, 13:
beta_{t-1} + c_t = (Pi_t + d_t) x + (Pi_t - d_t) z;  g = Pi - d, e = d_L = (b+1) d - 1;  delta_L, beta_L closed forms;
z^2 - b x' - (b+1) beta'_{L-2} = Q_L with x' = c(W+2), z = W+1."""
import sys, sympy as sp
sys.argv=["x","4","1"]
import ksp_rule as KR
W,x,z=sp.symbols("W x z")
ok=True
for T in (5,7,9,11,13):
    L=T-1; ns=list(sp.symbols("n0:%d"%T)); b,c=ns[L-1],ns[L]
    Pi=lambda k: sp.Mul(*[ns[u]+1 for u in range(k)])
    d=[0]
    for i in range(L+1): d.append(sp.expand((ns[i]+1)*d[i]+(-1)**i))
    beta=[sp.expand((ns[0]+1)*x+ns[0]*z)]
    for t in range(1,L): beta.append(sp.expand((ns[t]+1)*beta[t-1]+ns[t]*(x if t%2 else z)))
    lemA=all(sp.expand(beta[t-1]+(x if t%2 else z)-((Pi(t)+d[t])*x+(Pi(t)-d[t])*z))==0 for t in range(1,L))
    pr=lambda a_,b_: sp.Mul(*[ns[u]+1 for u in range(a_,b_+1)]) if a_<=b_ else 1
    g=sum(ns[j]*pr(j+1,L-2) for j in range(0,L-1) if j%2==0)
    e=sum(ns[j]*pr(j+1,L-1) for j in range(1,L) if j%2==1)
    P_,dd=Pi(L-1),d[L-1]
    ge=[sp.expand(g-(P_-dd))==0, sp.expand(e-d[L])==0, sp.expand(d[L]-((b+1)*dd-1))==0]
    be,de=KR.last_odd(ns)
    cf=[sp.expand(de-(b+1)*(P_-dd))==0, sp.expand(be-(c*(b+1)*(P_+dd)-c+(b+1)*(P_-dd)))==0]
    xp=c*(W+2); bp=sp.expand(beta[L-2].subs({x:xp,z:W+1}))
    QL=(W+1)**2-be*(W+2)+de
    fin=sp.expand((W+1)**2-b*xp-(b+1)*bp-QL)==0
    print(T,"lemma A",lemA,"g,e,d_L",ge,"closed forms",cf,"final",fin); ok&=lemA and all(ge) and all(cf) and fin
print("ALL",ok)
