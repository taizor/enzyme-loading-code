import sys, random, math; sys.path.insert(0,'lib')
from fractions import Fraction as Fr
import domains, exitd as X, sympy as sp, core_d as K
cols={ci:cv for ci,cv in X.columns()}
n,W=K.n,K.W
fns={ci:[sp.lambdify((n,W),e) for e in cv] for ci,cv in cols.items()}
def E(ns,p,a,b): return sum(ns[k]*domains.pr(ns,k+1,b) for k in range(a,b+1) if k%2==p)
mode=sys.argv[1]
rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 5); worst={}
for trial in range(6000):
    T=rnd.randint(5,10); ns=[rnd.choice([1,1,1,1,2,3,5]) for _ in range(T)]; L=T-1; c=ns[L]
    rl=domains.rule(ns)
    Xch=[ns[0]+1]
    for t in range(1,L): Xch.append((ns[t]+1)*Xch[-1]+(ns[t] if t%2 else 0))
    PiL=domains.pr(ns,0,L-1)
    if (L-1)%2: bl=2*PiL+(c-1)*Xch[L-1]-1
    else:
        G=E(ns,0,0,L-2); bl=c*Xch[L-1]+G+c
    if mode=='beta': W1=max([b for b,d in rl]+[bl])
    else: W1=max([b for b,d in rl]+[bl]+[math.floor((b+math.sqrt(b*b+4*(b-d)))/2) for b,d in rl])
    for j in range(1,L-2):
        D=1+Fr(2*(ns[j]+1)*Xch[j-1],W1); rho=D*Xch[j]/W1; P=domains.pr(ns,j+1,L-1); kap=2*(P-1)*rho
        XL=Xch[L-1]
        A,B=((D*XL+kap, D*(XL-1)+kap) if (L-1)%2 else (D*(XL-1)+kap, D*XL+kap))
        for s in range(j+1,L):
            Q3=domains.pr(ns,s+1,L-1); e3=XL-Q3*Xch[s]
            sh=D*(Xch[s-1]-1)*Q3
            ex=(Q3 if (s%2 or ns[s]>=2) else 0) if (L-1)%2 else 2*e3
            for ci,blk in (('last-175','K'),('last-181','K'),('last-247','U'),('last-255','U')):
                col=[Fr(f(c,W1-1)) for f in fns[ci]]
                ix=(0,1,2) if blk=='U' else (4,3,5)
                lead,oth,x2=(col[i] for i in ix)
                r=-A+sh+ex if blk=='U' else A-sh-ex   # K upper end = U lower magnitude
                v=lead-abs(oth)*rho+x2*r
                rel=v/lead
                if ci not in worst or rel<worst[ci][0]: worst[ci]=(float(rel),ns,j,s)
for k,v in sorted(worst.items()): print(k,v)
