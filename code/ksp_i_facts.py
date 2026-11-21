"""Class (i): numerical checks of the inputs of ksp_i_deadabs.py at random sizes, exact integers where possible.
 (1) for every stop tier tau: K = n_tau c_tau M_tau >= 2 n0, D = beta_tau - delta_tau >= (n_L - 1)K + 1, A_tau <= X_{L-1} - 1,
     beta_tau = (n_L+1)A_tau + K + S'_tau;
 (2) the chain bound used for the 56 dead pairs (same-sign: A M - S' m; small negative part: A q + (K + S') p, tau >= 1 for
     KP-alive starts) dominates the exact point-start dead support (ksp_i_dead.hD) at random sizes."""
import sys, random, numpy as np, sympy as sp
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_rule as KR
from ksp_norise_proof import chainAB, Xchain, pr
from ksp_i_dec import gens, Y0of
from ksp_i_dead import hD as hDpt
A=M.A; sys.argv=_A
random.seed(int(_A[1])); bad1=0; bad2=0; n2=0
for it in range(int(_A[2])):
    T=random.randint(4,9); ns=[random.choice([1,1,2,3,5,10,30]) for _ in range(T)]; L=T-1; c=ns[L]
    X=Xchain(ns,L-1); fo=KR.rule_forms(ns)
    for tau in range(L):
        Aa,Seq,Sne=chainAB(ns,tau); b,d=[int(x) for x in fo[tau]]; Aa,Sne=int(Aa),int(Sne)
        K=b-(c+1)*Aa-Sne
        Pi=pr(ns,0,tau-1); dd=0
        for i in range(tau): dd=(ns[i]+1)*dd+(-1)**i
        if K!=ns[tau]*(Pi-dd)*pr(ns,tau+1,L-1): bad1+=1
        if not (K>=2*ns[0] and b-d>=(c-1)*K+1 and Aa<=X-1): bad1+=1
    if T>7: continue
    Wv=M.wclosed(ns); starts=[A.mat(e,ns[0],Wv,1,9)[0] for e in M.START["closed"][1]]; G=gens(ns,Wv)
    for si,v0 in enumerate(starts):
        Y0=Y0of(v0)[0]
        if Y0 is None: continue
        kU,kP=v0[0:2],v0[3:5]; pU=np.array([-kU[1],kU[0]]); pP=np.array([-kP[1],kP[0]]); kpst=np.any(v0[6:9])
        for gi in (20,21,24,25):
            g=G[gi]; w=g[2]*pU+g[5]*pP
            if not np.any(w): continue
            hd=hDpt(ns,Wv,Y0,-w[None,:],kpst)[1][0]
            if not np.isfinite(hd): continue
            big,small=max(abs(w[0]),abs(w[1])),min(abs(w[0]),abs(w[1])); mixed=w[0]*w[1]<0
            ubs=[]
            for tau in range(1 if kpst else 0,L):
                Aa,Seq,Sne=[float(x) for x in chainAB(ns,tau)]; b=float(fo[tau][0]); K=b-(c+1)*Aa-Sne
                ubs.append(Aa*big+((K+Sne)*small if mixed else -Sne*small))
            n2+=1
            if hd>max(ubs)*(1+1e-12)+1e-9: bad2+=1
print(f"(1) chain facts: {bad1} violations;  (2) chain bound >= exact h^D: {bad2} violations in {n2} cases")
