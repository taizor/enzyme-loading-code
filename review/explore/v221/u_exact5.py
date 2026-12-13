import sys, pickle, random; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, core_d as K
from fractions import Fraction as Fr
db=K.load_db(); n=K.n; W=K.W
a,b,c=sp.symbols('a b c',positive=True)
H0=[]
for r in db['types']['first']:
    E=K.s53(r); v=[sp.expand(E.get(('001001',c_),0)) for c_ in K.L1]
    if v[0]==1: H0.append((sp.lambdify(n,v[1]),sp.lambdify(n,v[2])))
def h_exact(ns,u):           # support function after tiers 0..len(ns)-1 via Lemma S64
    n0=ns[0]
    p=max(Fr(y1(n0))*u[0]+Fr(y2(n0))*u[1] for y1,y2 in H0)
    q=max(-(Fr(y1(n0))*u[0]+Fr(y2(n0))*u[1]) for y1,y2 in H0)
    for nn in ns[1:]:
        mp=max((nn+(1 if u[j]>0 else 0))*u[j] for j in (0,1)); mq=max((nn+(1 if -u[j]>0 else 0))*(-u[j]) for j in (0,1))
        p,q=max(nn*p+mp,(nn+1)*q-nn*min(u)),max(nn*q+mq,(nn+1)*p+nn*max(u))
    return p
def sided(ns,u):
    X=1;Z=0
    for t,nn in enumerate(ns):
        X,Z=(nn+1)*X+(nn if t%2 else 0),(nn+1)*Z+(0 if t%2 else nn)
    M=max(abs(u[0]),abs(u[1])); m=min(abs(u[0]),abs(u[1]))
    return X*M+Z*m
targets=[u for u in pickle.load(open('/tmp/w/u_still2.pkl','rb'))]
f=[[sp.lambdify((a,b,c,W),x) for x in u] for u in targets]
rnd=random.Random(3); neg=0; ratio=[]; bads=[]
import domains
for k,fu in enumerate(f):
    worst=None
    for _ in range(30):
        Lm3=rnd.choice([1,3]); ns=[rnd.choice([1,1,2,3]) for _ in range(Lm3+1)]
        av,bv,cv=rnd.choice([1,1,2,3,4]),rnd.choice([1,1,2,3,4]),rnd.choice([1,1,2,3,4])
        full=ns+[av,bv,cv]; L=len(full)-1
        rl=domains.rule(full)
        PiL=domains.pr(full,0,L-1)
        Xc=[full[0]+1]
        for t in range(1,L): Xc.append((full[t]+1)*Xc[-1]+(full[t] if t%2 else 0))
        E0=sum(full[k2]*domains.pr(full,k2+1,L-2) for k2 in range(0,L-1) if k2%2==0)
        bl=2*PiL+(cv-1)*Xc[L-1]-1 if (L-1)%2 else cv*Xc[L-1]+E0+cv
        import math
        roots=[]
        for be,de in rl:
            # (W+1)^2 - be (W+2) + de = 0 -> z^2 - be z - (be - de) = 0
            roots.append((be+math.sqrt(be*be+4*(be-de)))/2-1)
        if (L-1)%2==0:   # even T: Q_L = z^2 - beta_L z - (beta_L - delta_L) (S90 closed forms)
            X=Xc[L-2]; Zs=E0; Pis=domains.pr(full,0,L-2)
            bL=cv*(bv+1)*X+Zs+cv; bmd=Zs*cv*(bv-1)+2*bv*cv*(X-Pis)+bv*cv
            roots.append((bL+math.sqrt(bL*bL+4*bmd))/2-1)
        else:
            E1=sum(full[k2]*domains.pr(full,k2+1,L-1) for k2 in range(0,L) if k2%2==1)
            bL=full[0]*domains.pr(full,1,L)+cv*(2*E1+1)+sum(full[j]*domains.pr(full,j+1,L) for j in range(2,L-1) if j%2==0)
            dL=sum(full[k2]*domains.pr(full,k2+1,L-1) for k2 in range(0,L) if k2%2==0); bmd=bL-dL
            roots.append((bL+math.sqrt(bL*bL+4*bmd))/2-1)
        Wv=max(max(roots),bl-1)
        Wv=Fr(math.ceil(Wv*10**6),10**6)
        sf,s1,s2=(Fr(g(av,bv,cv,Wv)) for g in fu)
        d=(-s1,-s2)
        Fe=sf-h_exact(ns,d); Fs=sf-sided(ns,d)
        if worst is None or Fe<worst[0]: worst=(Fe,Fs,full,Wv)
    if worst[0]<0: neg+=1; bads.append(k)
    if False: print(k, float(worst[0]), float(worst[1]), worst[2])
print('targets with exact F<0 at W = max rule/last forms - 1:',neg,'of',len(targets))

import pickle; pickle.dump(bads,open('/tmp/w/u_badidx_odd.pkl','wb'))
