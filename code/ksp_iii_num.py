"""(iii) no rise: exact minimum (enumeration) of open-start two-variable first letter + single-variable level-1 letters on
tiers 1..L-1 + GENF, at W = W*(n', n0..nL) for n' = 1, 2, 5.  Usage: ksp_iii_num.py seed nsizes"""
import sys, random, numpy as np
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M
A=M.A; sys.argv=_A
random.seed(int(_A[1])); worst=np.inf; arg=None
for it in range(int(_A[2])):
    T=random.randint(int(__import__("os").environ.get("TLO","3")),int(__import__("os").environ.get("THI","6"))); ns=[random.choice([1,1,2,3,5,10,30]) for _ in range(T)]; L=T-1
    for npr in (1,2,5):
        Wv=M.wclosed([npr]+ns)
        V=M.stack([A.mat(e,ns[0],Wv,1,9) for e in M.START["open"][0]])
        for t in range(1,L): V=M.stack(M.fw(M.MID11,ns[t],Wv,V))
        R=np.zeros((len(A.GENF),9))
        for k,ents in enumerate(A.GENF):
            for j,f in ents: R[k,j]=f(ns[L],Wv)
        P=V@R.T; Q=np.abs(V)@np.abs(R).T; Q[Q==0]=1; m=(P/Q).min()
        if m<worst: worst,arg=m,(ns,npr)
print("open no-rise: min value/scale at W*(n',rest):",worst,arg)
