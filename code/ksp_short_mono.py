"""Gaps found by the referees, closed symbolically:
(a) (H1) for T = 3 -> 2: W*(n0, n1, n2) >= W*(n0, n1) and >= W*(n1, n2), where W*(m0, m1) = max(a, r) (Theorem 38),
    a = m1(m0+2) - 1, r the largest root of q(W) = W^2 - bW - c, b = m0(m1+2) - 2, c = 2m0(m1+1) - 1.  Certificate:
    some form Q_i of the 3-tier path has Q_i(a) <= 0 (so its largest root is >= a), and some Q_k has q - Q_k >= 0 for W >= 0
    (so Q_k(r) <= 0); all coefficientwise in n_t = 1 + a_t (and W).  Also T = 2 -> 1: max(a, r) >= 2 n_t - 1.
(b) closed one-tier problems: every first letter with an INIT -> FINAL entry is positive for W >= 2n - 1."""
import sys, sympy as sp
sys.argv=["x","4","1"]
import ksp_l1class as A, ksp_mitm as M
a0,a1,a2,w=sp.symbols("a0 a1 a2 w",nonnegative=True); W=sp.Symbol("W")
N=[1+a0,1+a1,1+a2]; V=(a0,a1,a2,w)
def nn(e):
    e=sp.expand(e); return e==0 or all(c>=0 for c in sp.Poly(e,*V).coeffs())
F=[(sp.expand(be),sp.expand(de)) for be,de in A.all_forms(N)]
Q=[(W+1)**2-be*(W+2)+de for be,de in F]
ok=True
for name,(m0,m1) in (("(n0,n1)",(N[0],N[1])),("(n1,n2)",(N[1],N[2]))):
    aa=m1*(m0+2)-1; bb=m0*(m1+2)-2; cc=2*m0*(m1+1)-1; q=W**2-bb*W-cc
    ra=[i for i,Qi in enumerate(Q) if nn(-Qi.subs(W,aa))]
    rr=[i for i,Qi in enumerate(Q) if nn((q-Qi).subs(W,w))]
    print("T=3 -> sub-path",name,": forms with Q_i(a) <= 0:",ra,"; forms with q - Q_k >= 0 on W >= 0:",rr)
    ok&=bool(ra) and bool(rr)
m0,m1=N[0],N[1]; aa=m1*(m0+2)-1; bb=m0*(m1+2)-2
r1=nn(aa-(2*m1-1)); r2=nn(bb-(2*m0-1))
print("T=2 -> 1: a >= 2n1 - 1:",r1,"; r > b >= 2n0 - 1:",r2); ok&=r1 and r2
n,Ws=sp.symbols("n W"); s_,b_=sp.symbols("s b_",nonnegative=True)
cnt=0; bad=0
for Lt,(vb,ch) in M.LET["first"]:
    e=Lt.get((M.TL.INIT,M.TL.FINAL))
    if e is None or sp.sympify(e)==0: continue
    cnt+=1
    p=sp.expand(sp.sympify(e).subs(Ws,2*n-1+s_).subs(n,1+b_))
    if not all(c>0 for c in sp.Poly(p,b_,s_).coeffs()): bad+=1; print("  not positive:",vb,sp.factor(e))
print("closed one-tier: first letters with INIT -> FINAL entry:",cnt,"not positive:",bad); ok&=bad==0
print("ALL:",ok)
