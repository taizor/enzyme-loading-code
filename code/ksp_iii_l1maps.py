"""Level-1 single-variable middle letters (MID11): symbolic 9x9 matrices; U block (f, y1, y2) and K/P blocks."""
import sys, pickle, sympy as sp
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_l1class as A
n,W=sp.symbols("n W")
print(len(A.LET["mid"]),"mid letters; first entry type:",type(A.LET["mid"][0]))
k=0
out=[]
for idx,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)!=1: continue
    Mx=sp.Matrix(9,9,lambda i,j: sp.sympify(Lt.get((A.L1[i],A.L1[j]),0)))
    out.append((idx,vb,Mx))
print(len(out),"single-variable letters")
if len(_A)>1:
    for idx,vb,Mx in out[:int(_A[1])]:
        print(idx,vb); sp.pprint(Mx)
pickle.dump([(i,v,M) for i,v,M in out],open("ksp_iii_l1maps.pkl","wb"))
