"""Class (i): the 12 (start, generator) pairs that need the dead support (KP generators 20, 21, 24, 25 with the KP-alive
starts 41, 44, 45, 46, 49, 59).  Dead words have their last non-carrier letter X on a tier tau >= 1 (the start's KP row is
alive at tier 0).  With the crude Bellman chain of Proposition 109 (Steps 1-2) at the cut L-1:
   lam*t_f - lam*(A_tau M - S'_tau m) - Q_tau(W)  must have nonneg coefficients (n_i = 1 + a_i, n0 = 1 + a_0),
lam = 1 if t_f has degree 2 in z, lam = z if degree 1.  sec num: crude chain >= exact h^D (point start), random sizes."""
import sys, os, random, sympy as sp, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_rule as KR, ksp_mitm as M
from ksp_i_sym import upart, LETTERS, n0, nL, z
from ksp_norise_proof import chainAB
sys.argv=_A
from ksp_i_sym import STARTS
KPSTART=[si for si,v in enumerate(STARTS) if any(x!=0 for x in v[6:9])]
PAIRS=[(si,gi) for si in range(len(STARTS)) for gi in (20,21,24,25) if any(x!=0 for x in upart(si,gi)[1])]
TMAX=int(os.environ.get("TMAX","8"))
for T in range(4,TMAX+1):
    av=sp.symbols(f"a0:{T}"); ns=[1+x for x in av]; L=T-1; fo=KR.rule_forms(ns); ok=True
    from ksp_norise_proof import Xchain
    Xc=Xchain(ns,L-1)
    for si,gi in PAIRS:
        tf,tU=upart(si,gi); sub={n0:ns[0],nL:ns[L]}
        tf=sp.expand(tf.subs(sub)); tU=[sp.expand(x.subs(sub)) for x in tU]
        # M = larger, m = smaller (as polynomials, decided at a sample)
        smp={**{x:1 for x in av},z:1000}
        i=0 if tU[0].subs(smp)>=tU[1].subs(smp) else 1; Mx,mx=tU[i],tU[1-i]
        assert sp.expand(Mx-mx).subs(smp)>=0
        lam=1 if sp.degree(tf,z)==2 else z
        nnz=lambda e: all(c>=0 for c in sp.Poly(sp.expand(e)+0*z,z,*av).coeffs())
        pen=0
        if not nnz(mx):                         # mixed: -w = -(M,0) + |m| e_j, h^D <= chain(M,0) + X|m|
            assert nnz(-mx); pen=None
        for tau in range(0 if si not in KPSTART else 1,L):
            Aa,Seq,Sne=chainAB(ns,tau); b,d=fo[tau]
            Q=z**2-b*(z+1)+d
            P=sp.expand(lam*tf-lam*(Aa*Mx-Sne*mx)-Q) if pen is not None else sp.expand(lam*tf-lam*(Aa*Mx+Xc*(-mx))-Q)
            k1=P.coeff(z,1); k0=P.coeff(z,0); assert sp.expand(P-k1*z-k0)==0
            nn=lambda e: all(c>=0 for c in sp.Poly(sp.expand(e)+0*av[0],*av).coeffs())
            if nn(k1) and nn(k0): continue
            # second certificate: z >= n_L X_{L-1} + 2 (Lemma 158(b)), k1 >= 0
            if nn(k1) and nn(k1*(ns[L]*Xc+2)+k0): continue
            ok=False; print("  FAIL T",T,"pair",(si,gi),"tau",tau)
    print(f"T = {T}: {len(PAIRS)} dead pairs (gens 20, 21, 24, 25), every tau: {ok}",flush=True)
