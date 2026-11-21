"""Class (i): for KP generators, which (start, gen) pairs FAIL the full condition t_f >= h(-t_U) somewhere (so need the dead
support), and what are their direction types?"""
import sys, random, numpy as np, sympy as sp
_A=sys.argv[:]; sys.argv=["x","4","1"]
import ksp_mitm as M
from ksp_i_dec import gens, Y0of, hpt
from ksp_i_sym import upart, STARTS, GENS, NOKP, n0, nL, z
A=M.A; sys.argv=_A
random.seed(7); fails={}
sizes=[(1,1,1,1),(1,1,1,1,1),(2,1,2,2,1,3),(1,2,1,1,30),(1,10,10,30),(1,1,1,1,1,1,1),(1,100,5,1,100)]
for _ in range(int(_A[1])):
    T=random.randint(4,8); sizes.append(tuple(random.choice([1,1,1,2,3,5,10,30,100]) for _ in range(T)))
for ns in sizes:
    ns=list(ns); Wv=M.wclosed(ns); starts=[A.mat(e,ns[0],Wv,1,9)[0] for e in M.START["closed"][1]]
    G=gens(ns,Wv)
    for si,v0 in enumerate(starts):
        Y0=Y0of(v0)[0]; kU,kP=v0[0:2],v0[3:5]; pU=np.array([-kU[1],kU[0]]); pP=np.array([-kP[1],kP[0]])
        for gi,g in enumerate(G):
            if gi in NOKP: continue
            base=kU@g[0:2]+kP@g[3:5]; w=g[2]*pU+g[5]*pP
            if not np.any(w): continue
            h=hpt(ns,Wv,Y0,-w[None,:])[0][0]; m=(base-h)/max(abs(base),1e-300)
            if m<0: fails[(si,gi)]=min(fails.get((si,gi),9),m)
def kind(si,gi):
    tf,tU=upart(si,gi); vals=[x.subs({n0:2,nL:3,z:1000}) for x in tU]
    return "same" if vals[0]*vals[1]>0 else ("axis" if 0 in vals else "mixed")
from collections import Counter
print("failing KP pairs:",len(fails),Counter(kind(*k) for k in fails))
print(sorted(set(gi for si,gi in fails)))
for (si,gi),m in sorted(fails.items()):
    tf,tU=upart(si,gi); print(si,"(letter",__import__('ksp_i_sym').LETTERS[si],")",gi,round(m,4),"t_f =",sp.factor(tf),"t_U =",[sp.factor(x) for x in tU])
