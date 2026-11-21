"""(iii) no rise: are the open-start U ratios y0 (after the two-variable letter on tier 0) inside the closed sets of the
EXTENDED path (n', n0, ...) after its tier 1:  (R1) every y0 in conv H'_1;  (R2) the open starts without a K or P row have
y0 in conv D'_1 (dead set: last non-carrier X).  LP at numeric (n', n0, W)."""
import sys, numpy as np
sys.argv=["x","4","1"]
import ksp_mitm as M, ksp_l1class as A
from scipy.optimize import linprog
def maps(n,Wv,kind=None):
    out=[]
    kinds=[kind] if kind else ["C0","C1","FC","X"]
    for k in kinds:
        for e in A.MID[k]:
            m=A.mat(e,n,Wv); out.append((m[1,1],m[0,1:3].copy()))
    return out
def H0(n,Wv):
    P=[]
    for e in M.START["closed"][0]:
        r=A.mat(e,n,Wv,1,9)[0]
        if abs(r[0])>0: P.append(r[1:3]/r[0])
    return np.array(P)
def D0(n,Wv):
    P=[]
    for e in A.FIRST["X"]:
        r=A.mat(e,n,Wv,1,9)[0]; P.append(r[1:3]/r[0])
    return np.array(P)
def inhull(y,P):
    Aeq=np.vstack([P.T,np.ones(len(P))]); beq=np.r_[y,1.0]
    return linprog(np.zeros(len(P)),A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*len(P),method="highs").status==0
bad=[]
for npr in (1,2,3,10):
    for n0 in (1,2,3,5,10,40):
        for Wv in (2*n0+1.0, 6.0*n0, 30.0*n0, 1e4):
            Hp=np.array([g*y+v for g,v in maps(n0,Wv) for y in H0(npr,Wv)])
            Dp=np.array([g*y+v for g,v in maps(n0,Wv,"X") for y in H0(npr,Wv)]+[g*y+v for g,v in maps(n0,Wv,"C0") for y in D0(npr,Wv)])
            for e in M.START["open"][0]:
                v=A.mat(e,n0,Wv,1,9)[0]
                if abs(v[0])==0: continue
                y=v[1:3]/v[0]; dead=not np.any(v[3:9])
                if not inhull(y,Hp): bad.append(("R1",npr,n0,Wv,tuple(np.round(y,3))))
                if dead and not inhull(y,Dp): bad.append(("R2",npr,n0,Wv,tuple(np.round(y,3))))
print("violations:",len(bad)); print(bad[:10])
