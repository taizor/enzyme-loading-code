exec(open('/tmp/w22/dead_explore.py').read().split('rnd=random.Random(1)')[0])
import random
rnd=random.Random(3); res={}
for _ in range(3000):
    T=rnd.randint(0,9); ns=[rnd.randint(1,6) for _ in range(T+1)]
    o=run(ns,(1,1)); oe=run(ns,(1,0)); oe2=run(ns,(0,1))
    Xv,Zv,Pi=ns[0]+1,ns[0],ns[0]+1; XS=[(Xv,Zv,Pi)]
    for t,n in enumerate(ns[1:],1):
        Xv,Zv,Pi=(n+1)*Xv+(n if t%2 else 0),(n+1)*Zv+(0 if t%2 else n),Pi*(n+1); XS.append((Xv,Zv,Pi))
    for t in range(T+1):
        X_,Z_,P_=XS[t]; hp,hm,gp,gm=o[t]
        for nm,val in (('G(-11)',gm),('G(11)',gp),('h(-11)',hm),('h(11)',hp),('G(-e1)',oe[t][3]),('G(-e2)',oe2[t][3]),('G(e1)',oe[t][2])):
            for cand,cv in (('P-1',P_-1),('X-Z',X_-Z_),('Z',Z_),('0',0),('X-1-odd',X_-1-t%2),('X-1',X_-1),('X-Z-1',X_-Z_-1),('P-2',P_-2)):
                k=(nm,cand,t%2,t==0); r=res.setdefault(k,[10**9,-10**9]); r[0]=min(r[0],cv-val); r[1]=max(r[1],cv-val)
for k,v in sorted(res.items()):
    if v[0]>=0 and v[0]<=2: print(k,v)
