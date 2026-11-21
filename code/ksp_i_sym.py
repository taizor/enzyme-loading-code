"""Class (i): symbolic U parts (t_f, t_U) of every (start, generator) pair, in n0, n = n_L, z = W + 1.
value = t_f + t_U.Y (Lemma 110), t_f = kU.G_KU[:2] + kP.G_PU[:2], t_U = G_KU[2] perp(kU) + G_PU[2] perp(kP)."""
import sys, pickle, sympy as sp
sys.argv=["x","4","1"]
import ksp_l12class as B, ksp_l1class as A, ksp_tletters as TL
n,W=sp.symbols("n W"); n0,nL,z=sp.symbols("n0 nL z",positive=True)
GF=set(pickle.load(open("ksp_tgens_first.pkl","rb")))
STARTS=[]; LETTERS=[]
for k,(Lt,(vb,ch)) in enumerate(A.LET["first"]):
    if len(vb)==2 and k in GF:
        STARTS.append([sp.expand(sp.sympify(Lt.get((TL.INIT,st),0)).subs({n:n0,W:z-1})) for st in B.L2]); LETTERS.append(k)
GENS=[]
for c in B.GEN2:
    d={B.L2.index(B.ST2[j]):sp.sympify(e) for j,e in c.items()}
    GENS.append([sp.expand(sp.sympify(d.get(i,0)).subs({n:nL,W:z-1})) for i in range(9)])
NOKP=[k for k,g in enumerate(GENS) if all(x==0 for x in g[6:9])]
def upart(si,gi):
    v,g=STARTS[si],GENS[gi]
    kU,kP=v[0:2],v[3:5]; pU=(-kU[1],kU[0]); pP=(-kP[1],kP[0])
    tf=sp.expand(kU[0]*g[0]+kU[1]*g[1]+kP[0]*g[3]+kP[1]*g[4])
    tU=(sp.expand(g[2]*pU[0]+g[5]*pP[0]),sp.expand(g[2]*pU[1]+g[5]*pP[1]))
    return tf,tU
if __name__=="__main__":
    from collections import Counter
    pat=Counter()
    for si in range(len(STARTS)):
        for gi in range(len(GENS)):
            tf,tU=upart(si,gi)
            if tU==(0,0): continue
            s=[sp.sign(sp.limit(x/z,z,sp.oo).subs({n0:2,nL:3})) if sp.limit(x/z,z,sp.oo).subs({n0:2,nL:3})!=0 else sp.sign(x.subs({n0:2,nL:3,z:1000})) for x in tU]
            kind="same" if s[0]*s[1]>0 else ("axis" if 0 in s else "mixed")
            pat[(gi in NOKP, kind)]+=1
    print(pat)
