import sys, math, itertools; sys.path.insert(0,'lib')
from fractions import Fraction as Fr
import domains, transport as T, exitd as X, sympy as sp, core_d as K
ns=[int(x) for x in sys.argv[1].split(',')]; j=int(sys.argv[2]); s=int(sys.argv[3]); W1=Fr(sys.argv[4]); ci=sys.argv[5]; blk=sys.argv[6]
L=len(ns)-1; c=ns[L]
Xch=[ns[0]+1]
for t in range(1,L): Xch.append((ns[t]+1)*Xch[-1]+(ns[t] if t%2 else 0))
D=1+Fr(2*(ns[j]+1)*Xch[j-1],1)/W1; rho=D*Xch[j]/W1
Lt=T.letters(); n=T.n
cv={a:b for a,b in X.columns()}[ci]
col=[Fr(int(sp.sympify(e).subs({K.n:c,K.W:0})))+Fr(int(sp.Poly(sp.sympify(e),K.W).coeff_monomial(K.W)))*(W1-1) for e in cv]
sj=Xch[j]-(1 if j%2 else 0)
lo0,hi0=((-Xch[j]*D, sj*D) if blk=='U' else (-sj*D, Xch[j]*D))
if j%2==0: lo0,hi0=-Xch[j]*D, Xch[j]*D
worst=None
for w in itertools.product(sorted(Lt), repeat=L-1-j):
    last_nc=max([j+1+i for i,nm in enumerate(w) if nm not in T.CARRIERS], default=None)
    if last_nc!=s or w[s-j-1][:2]==T.EXIT[blk]: continue
    nonc0=[nm for nm in w if nm[:2]!='C0']
    if not nonc0 or nonc0[-1][:2]==T.EXIT[blk]: continue
    G_,V1,V2=Fr(1),Fr(0),Fr(0)
    for t,nm in zip(range(j+1,L),w):
        g,v1,v2=(Fr(int(e.subs(n,ns[t]))) for e in Lt[nm]); G_,V1,V2=g*G_,g*V1+v1,g*V2+v2
    for r in (lo0,hi0):
        for r1 in (-rho,rho):
            if blk=='U': rp=G_*r+V2-V1*r1; v=col[0]+col[1]*r1+col[2]*rp
            else: rp=G_*r-V1+V2*r1; v=col[4]+col[3]*r1+col[5]*rp
            if worst is None or v<worst[0]: worst=(v,w)
print('actual min value/W1', float(worst[0]/W1), worst[1])
