import sys, pickle, random, math; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lib'))
import sympy as sp, domains, h1
from fractions import Fraction as Fr
exec(open('/tmp/w22/dead_explore.py').read().split('rnd=random.Random(1)')[0])
d=pickle.load(open('/tmp/w22/ct.pkl','rb')); T=d['tails']
a,b,c=sp.symbols('a b c',positive=True); W=sp.Symbol('W')
def zstar(ns):
    be,de=h1.Path([('t',x-1) for x in ns]).forms()['L']
    fms=list(domains.rule(ns))+[(int(be),int(de))]
    r=max((B+math.sqrt(B*B+4*(B-D)))/2 for B,D in fms); return Fr(math.ceil(r*10**6),10**6)
def chain_bound(pre,M,m):
    Tt=len(pre)-1; X=[pre[0]+1]; P=[pre[0]+1]
    for t,n in enumerate(pre[1:],1): X.append((n+1)*X[-1]+(n if t%2 else 0)); P.append(P[-1]*(n+1))
    best=None
    for tau in range(Tt+1):
        if tau==0: D=pre[0]*(M-m)
        else:
            p=(tau-1)%2; Xs_p=X[tau-1] if p==0 else X[tau-1]-1; Xs_m=X[tau-1]-1 if p==0 else X[tau-1]
            D=pre[tau]*max((M-m)*Xs_p+m*(P[tau-1]-1)+M,(M-m)*Xs_m+m*(P[tau-1]-1)-m)
        for s in range(tau+1,Tt+1):
            D=(pre[s]+1)*D+pre[s]*(M if (Tt-s)%2==0 else -m)
        best=D if best is None else max(best,D)
    return best
rnd=random.Random(2); stats={}; tl=sorted(T,key=str)
for _ in range(1500):
    t=rnd.choice(tl); Lm3=rnd.randint(0,6); ns=[rnd.choice([1,1,2,3]) for _ in range(Lm3+1)]+[rnd.choice([1,1,2,3]) for _ in range(3)]
    av,bv,cv=ns[-3:]; z=zstar(ns); Wv=z-1
    sf,u1,u2=[Fr(str(sp.expand(x.subs({a:av,b:bv,c:cv,W:sp.Rational(Wv.numerator,Wv.denominator)})))) for x in t[:3]]
    pre=ns[:Lm3+1]; hp,hm,gp,gm=run(pre,(u1,u2))[-1]; M,m=max(u1,u2),min(u1,u2)
    cb=chain_bound(pre,M,m); assert cb>=gm, (pre,cb,gm)
    key=(Lm3%2,(av,bv,cv)==(1,1,1)); s=stats.setdefault(key,[9,9,0]); s[0]=min(s[0],float((sf-gm)/sf)); s[1]=min(s[1],float((sf-cb)/sf)); s[2]+=1
print(stats)
