exec(open('/tmp/w/u_diag.py').read().split("rnd=random.Random(11)")[0])
import math, random
still5=set(pickle.load(open('/tmp/w/u_still5.pkl','rb')))
idx=[k for k,u in enumerate(targets) if u in still5 and k not in bad]
def newbound(ns,d):
    X=1;Z=0;Pi=1
    for t,nn in enumerate(ns): X,Z=(nn+1)*X+(nn if t%2 else 0),(nn+1)*Z+(0 if t%2 else nn); Pi*=nn+1
    par=(len(ns)-1)%2
    M,m=max(abs(d[0]),abs(d[1])),min(abs(d[0]),abs(d[1]))
    if d[0]*d[1]>0:
        larger=(d[0]>0) if par==0 else (d[0]<0)
        return (M-m)*(X if larger else X-1)+m*(Pi-1)
    if d[0]==0 and d[1]==0: return 0
    big=d[0] if abs(d[0])>=abs(d[1]) else d[1]
    larger=(big>0) if par==0 else (big<0)
    return X*M+Z*m if larger else (X-1)*M+(Z+1)*m
rnd=random.Random(21); from collections import Counter; cnt=Counter()
for k in idx:
    fu=f[k]; flags=set()
    for _ in range(20):
        Lm3=rnd.randint(0,4); ns=[rnd.choice([1,1,2,3]) for _ in range(Lm3+1)]
        av,bv,cv=(rnd.choice([1,1,2,3,4]) for _ in range(3)); full=ns+[av,bv,cv]; L=len(full)-1
        rl=domains.rule(full); roots=[(be+math.sqrt(be*be+4*(be-de)))/2-1 for be,de in rl]
        Wq=Fr(max(roots)).limit_denominator(10**6)
        sf,s1,s2=(Fr(g(av,bv,cv,Wq)) for g in fu); d=(-s1,-s2)
        if sf-h_exact(ns,d)<0: flags.add('exactneg')
        elif sf-newbound(ns,d)<0: flags.add('boundloose')
    cnt['exactneg' if 'exactneg' in flags else ('boundloose' if 'boundloose' in flags else 'bound_ok_at_Wmax_rule')]+=1
print(cnt)
