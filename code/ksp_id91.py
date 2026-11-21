"""Theorem 91, tau = 1: P_1 = z^2 - b x' - (b+1) C'_1 = Q_{L+1} for even T, with C'_1 the cost of the free word that stops
with C_1 = (n, (n+1, 0)) on tier 1 and uses the alternating carriers above (Lemma 90), x' = c(W+2), z = W+1.
Checks the closed form used in the text: C'_1 = A_x x' + A_z z, delta_{L+1} = (b+1) A_z, and the telescoping step."""
import sys, sympy as sp
sys.argv=["x","4","1"]
import ksp_rule as KR
W=sp.Symbol("W"); ok=True
for T in (4,6,8,10,12):
    L=T-1; ns=list(sp.symbols("n0:%d"%T)); b,c=ns[L-1],ns[L]; xp=c*(W+2); z=W+1
    pr=lambda a_,b_: sp.Mul(*[ns[u]+1 for u in range(a_,b_+1)]) if a_<=b_ else 1
    D=ns[1]*((ns[0]+1)*xp+ns[0]*z)+(ns[1]+1)*xp
    for t in range(2,L-1): D=(ns[t]+1)*D+ns[t]*(xp if t%2==0 else z)
    Ax=pr(2,L-2)*(ns[1]*(ns[0]+1)+ns[1]+1)+sum(ns[t]*pr(t+1,L-2) for t in range(2,L-1) if t%2==0)
    Az=pr(2,L-2)*ns[1]*ns[0]+sum(ns[t]*pr(t+1,L-2) for t in range(3,L-1) if t%2==1)
    be,de=KR.last_even(ns)[1]
    r=[sp.expand(D-(Ax*xp+Az*z))==0, sp.expand(de-(b+1)*Az)==0,
       sp.expand(sum(ns[t]*pr(t+1,L-2) for t in range(2,L-1))-(pr(2,L-2)-1))==0,
       sp.expand(z**2-b*xp-(b+1)*D-((W+1)**2-be*(W+2)+de))==0]
    print(T,r); ok&=all(r)
print("ALL",ok)
