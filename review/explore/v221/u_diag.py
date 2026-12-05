exec(open('/tmp/w/u_exact3.py').read().split("rnd=random.Random(3)")[0])
import math, random, domains
bad=set(pickle.load(open('/tmp/w/u_badidx.pkl','rb')))
still5=set(pickle.load(open('/tmp/w/u_still5.pkl','rb')))
idx=[k for k,u in enumerate(targets) if u in still5 and k not in bad]
print('non-coupled open',len(idx))
rnd=random.Random(11)
from collections import Counter
cnt=Counter()
for k in idx:
    fu=f[k]; res={'bL1':True,'WL1':True,'WL':True,'Wstar':True}
    for _ in range(25):
        Lm3=rnd.randint(0,4); ns=[rnd.choice([1,1,2,3]) for _ in range(Lm3+1)]
        av,bv,cv=(rnd.choice([1,1,2,3,4]) for _ in range(3)); full=ns+[av,bv,cv]; L=len(full)-1
        rl=domains.rule(full); Xc=[full[0]+1]
        for t in range(1,L): Xc.append((full[t]+1)*Xc[-1]+(full[t] if t%2 else 0))
        roots=[(be+math.sqrt(be*be+4*(be-de)))/2-1 for be,de in rl]
        PiL=domains.pr(full,0,L-1); E0=sum(full[k2]*domains.pr(full,k2+1,L-2) for k2 in range(0,L-1) if k2%2==0)
        if (L-1)%2==0:
            X=Xc[L-2]; Pis=domains.pr(full,0,L-2); bL=cv*(bv+1)*X+E0+cv; bmd=E0*cv*(bv-1)+2*bv*cv*(X-Pis)+bv*cv
        else:
            E1=sum(full[k2]*domains.pr(full,k2+1,L-1) for k2 in range(0,L) if k2%2==1)
            bL=full[0]*domains.pr(full,1,L)+cv*(2*E1+1)+sum(full[j]*domains.pr(full,j+1,L) for j in range(2,L-1) if j%2==0)
            dL=sum(full[k2]*domains.pr(full,k2+1,L-1) for k2 in range(0,L) if k2%2==0); bmd=bL-dL
        WL=(bL+math.sqrt(bL*bL+4*bmd))/2-1
        for key,Wv in (('bL1',rl[L-1][0]-1),('WL1',roots[L-1]),('WL',max(roots[L-1],WL)),('Wstar',max(max(roots),WL))):
            Wq=Fr(Wv).limit_denominator(10**6)
            sf,s1,s2=(Fr(g(av,bv,cv,Wq)) for g in fu)
            if sf-h_exact(ns,(-s1,-s2))<0: res[key]=False
    cnt[tuple(sorted(k2 for k2,v in res.items() if v))]+=1
print(cnt)
