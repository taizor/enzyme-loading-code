"""(iii) with a rise: the final inequality with ALL closed-form ingredients, over random size vectors (no enumeration):
sigma = Xh (W+1)/(W+1-Xh), eps = Xh/(W+1-Xh), Xh = (n_j+1) X_{j-1} + n_j, side-free |s| <= (sigma+1) M_j - 1,
W = Wlow = max(beta'_0 - 2, n_L X'_{L'-1} + 1) (n' = 1 worst? both n' = 1, 2 tested), every rise tier 1 <= j <= L-1,
every GEN2 lead row.  Reports the worst margin and the number of violations."""
import sys, random
_A=sys.argv[:]
sys.argv=["x","4","1"]
import ksp_rule as KR
from ksp_norise_proof import Xchain, pr
rows=lambda c,W:[(W+1,c,c+1),(W+c+1,0,c+1),(W-c+1,c,1),(W-c+1,0,c),(W+1,c+1,c),(W+c+1,1,c),(W+1,c,c),(W+c+1,1,c)]
random.seed(int(_A[1])); worst=(9,); worstE=(9,); bad=0; N=0
import sys as _s
for it in range(int(_A[2])):
    T=random.randint(2,12); ns=[random.choice([1,1,1,2,3,5,10,30,100,300,1000]) for _ in range(T)]; L=T-1
    if L<2: continue
    for npr in (1,2,5):
        e=[npr]+ns; b0=float(KR.rule_forms(e)[0][0]); Xp=Xchain(e,L)
        W=max(b0-2, ns[L]*Xp+1); c=ns[L]
        et=ns[0]**2/(W-ns[0]+1)
        for j in range(1,L):
            if j>=2: et=max(0.0,(ns[j-1]+1)*et-ns[j-1]*((j-1)%2))
            Xh=(ns[j]+1)*(Xchain(ns,j-1)+et)+ns[j]; Mj=pr(ns,j+1,L-1)
            if T<=4: continue
            N+=1
            if Xh>=W+1: bad+=1; continue
            sig=Xh*(W+1)/(W+1-Xh); eps=Xh/(W+1-Xh)
            for gt,gp,gk in rows(c,W):
                v=(gt-eps*gp-gk*((sig+1)*Mj-1))/gt
                if v<0: bad+=1
                if v<worst[0]: worst=(round(v,4),tuple(ns),npr,j)
                if et>0 and v<worstE[0]: worstE=(round(v,4),tuple(ns),npr,j,round(et,3))
print("worst with e>0:",worstE); print(f"cases {N}, violations {bad}, worst margin {worst}")
