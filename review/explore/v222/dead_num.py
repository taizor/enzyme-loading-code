import sys, pickle, random, math; sys.path.insert(0,'lib'); sys.path.insert(0,'/tmp/w22')
import sympy as sp, domains, h1
from fractions import Fraction as Fr
exec(open('/tmp/w22/dead_explore.py').read().split('rnd=random.Random(1)')[0])
d=pickle.load(open('/tmp/w22/ct.pkl','rb')); T=d['tails']
a,b,c=sp.symbols('a b c',positive=True); W=sp.Symbol('W')
def zstar(ns):
    be,de=h1.Path([('t',x-1) for x in ns]).forms()['L']
    fms=list(domains.rule(ns))+[(int(be),int(de))]
    r=max((B+math.sqrt(B*B+4*(B-D)))/2 for B,D in fms); return Fr(math.ceil(r*10**6),10**6)
rnd=random.Random(2); stats={}
tl=sorted(T,key=str)
for _ in range(1500):
    t=rnd.choice(tl); Lm3=rnd.randint(0,6); ns=[rnd.choice([1,1,2,3]) for _ in range(Lm3+1)]+[rnd.choice([1,1,2,3]) for _ in range(3)]
    av,bv,cv=ns[-3:]; z=zstar(ns); Wv=z-1
    f=[sp.Rational(str(sp.expand(x.subs({a:av,b:bv,c:cv,W:sp.Rational(Wv.numerator,Wv.denominator)})))) for x in t[:3]]
    sf,u1,u2=[Fr(str(x)) for x in f]
    pre=ns[:Lm3+1]; o=run(pre,(u1,u2)); hp,hm,gp,gm=o[-1]
    Xv=pre[0]+1
    for tt,n in enumerate(pre[1:],1): Xv=(n+1)*Xv+(n if tt%2 else 0)
    M=max(u1,u2); key=(Lm3%2, (av,bv,cv)==(1,1,1))
    ex=sf-gm; bd=sf-(Xv-1-Lm3%2)*M
    s=stats.setdefault(key,[10**9,10**9,0]); s[0]=min(s[0],float(ex/sf)); s[1]=min(s[1],float(bd/sf)); s[2]+=1
print(stats)
