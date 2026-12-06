exec(open('/tmp/w/u_diag.py').read().split("rnd=random.Random(11)")[0])
import math, random
still5=set(pickle.load(open('/tmp/w/u_still7.pkl','rb')))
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
        Xc=[full[0]+1]
        for t in range(1,L): Xc.append((full[t]+1)*Xc[-1]+(full[t] if t%2 else 0))
        PiL=domains.pr(full,0,L-1); E0=sum(full[k2]*domains.pr(full,k2+1,L-2) for k2 in range(0,L-1) if k2%2==0)
        bl=2*PiL+(cv-1)*Xc[L-1]-1 if (L-1)%2 else cv*Xc[L-1]+E0+cv
        Wlin=Fr(max(rl[L-1][0],rl[L-2][0],rl[0][0],bl)-1)
        Wall=Fr(max(max(x[0] for x in rl),bl)-1)
        for tag,Wq in (('lin3',Wlin),('linall',Wall)):
            sf,s1,s2=(Fr(g(av,bv,cv,Wq)) for g in fu); d=(-s1,-s2)
            if sf-newbound(ns,d)<0: flags.add(tag)
        Wr=Fr(max(roots)).limit_denominator(10**6)
        sf,s1,s2=(Fr(g(av,bv,cv,Wr)) for g in fu)
        if sf-h_exact(ns,(-s1,-s2))<0: flags.add('exactneg_roots')
    cnt[tuple(sorted(flags))]+=1
print(cnt)
