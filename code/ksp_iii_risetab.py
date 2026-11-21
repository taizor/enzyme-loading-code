"""Rise letters (two-variable middle letters, level 1 -> level 2), symbolically: for a level-1 prefix
v = (1, y1, y2 | c, d1, d2 | p, q1, q2), the rows of l = vR: KU = (kt, pt, kp), PU, KP.  Prints the distinct
(kt, pt, kp) forms of the KU row (the PU row is the mirror) and of the KP row."""
import sys, pickle, sympy as sp
sys.argv=["x","4","1"]
import ksp_l12class as B, ksp_l1class as A
n,W=sp.symbols("n W"); y1,y2,c,d1,d2,p,q1,q2=sp.symbols("y1 y2 c d1 d2 p q1 q2")
GM=set(pickle.load(open("ksp_tgens_mid.pkl","rb")))
v=[1,y1,y2,c,d1,d2,p,q1,q2]
RISE=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["mid"]):
    if len(vb)==2 and k in GM:
        Mx=[[sp.sympify(Lt.get((si,so),0)) for so in B.L2] for si in A.L1]
        l=[sp.expand(sum(v[i]*Mx[i][o] for i in range(9))) for o in range(9)]
        RISE.append((k,[x[0] for x in vb],l))
if __name__=="__main__":
    print(len(RISE),"rise letters")
    KU=set(); KP=set()
    for k,vb,l in RISE:
        KU.add(tuple(l[0:3])); KP.add(tuple(l[6:9]))
    print(len(KU),"distinct KU rows;",len(KP),"distinct KP rows")
    for r in list(KU)[:12]: print("KU",[sp.factor(x) for x in r])
    for r in list(KP)[:6]: print("KP",[sp.factor(x) for x in r])
