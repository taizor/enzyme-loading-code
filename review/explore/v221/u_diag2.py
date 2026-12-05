exec(open('/tmp/w/u_diag.py').read().split("rnd=random.Random(11)")[0])
import math, random
rnd=random.Random(12)
from collections import Counter
cnt=Counter(); ratios={}
for k in idx[:369]:
    fu=f[k]
    for _ in range(6):
        Lm3=rnd.randint(0,4); ns=[rnd.choice([1,1,2,3]) for _ in range(Lm3+1)]
        av,bv,cv=(rnd.choice([1,1,2,3,4]) for _ in range(3)); full=ns+[av,bv,cv]; L=len(full)-1
        rl=domains.rule(full); Wq=Fr(rl[L-1][0]-1)
        sf,s1,s2=(Fr(g(av,bv,cv,Wq)) for g in fu); d=(-s1,-s2)
        he=h_exact(ns,d); hs=sided(ns,d)
        sg=('+' if d[0]>0 else '-' if d[0]<0 else '0')+('+' if d[1]>0 else '-' if d[1]<0 else '0')
        par=(len(ns)-1)%2
        big='1' if abs(d[0])>=abs(d[1]) else '2'
        key=(sg,big,par)
        cnt[key]+=1
        if he>0: ratios.setdefault(key,[]).append(float(hs/he))
        if sf-hs<0 and sf-he>=0: cnt[('LOOSE',)+key]+=1
for k2,v in sorted(cnt.items(),key=lambda x:-x[1])[:20]: print(k2,v, round(max(ratios.get(k2,[1])),3) if k2[0]!='LOOSE' else '')
