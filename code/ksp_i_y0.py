"""Class (i): for each closed two-variable first letter (level-2 start), is there a common ratio Y0 (Lemma 110:
kp_U = perp(kU).Y0, kp_P = perp(kP).Y0) inside conv(H_0), the hull of the nine closed level-1 U ratios?  (LP)"""
import sys, numpy as np
sys.argv=["x","4","1"]
import ksp_mitm as M
A=M.A
from scipy.optimize import linprog
for n0 in (1,2,3,7):
    for Wv in (10.0*n0+5, 1000.0):
        H0=[]
        for e in M.START["closed"][0]:
            r=A.mat(e,n0,Wv,1,9)[0]
            if abs(r[0])>0: H0.append(r[1:3]/r[0])
        H0=np.array(H0); bad=[]
        for i,e in enumerate(M.START["closed"][1]):
            v=A.mat(e,n0,Wv,1,9)[0]; kU,kP=v[0:2],v[3:5]
            Aeq=[];beq=[]
            for k,kp in ((kU,v[2]),(kP,v[5])):
                if np.any(k): Aeq.append([-k[1],k[0]]@H0.T); beq.append(kp)
            Aeq.append(np.ones(len(H0))); beq.append(1.0)
            r=linprog(np.zeros(len(H0)),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=[(0,None)]*len(H0),method="highs")
            if r.status!=0: bad.append(i)
        print(f"n0={n0} W={Wv}: starts without Y0 in conv(H0): {bad}")
