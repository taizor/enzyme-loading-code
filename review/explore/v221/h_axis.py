exec(open('/tmp/w/u_exact.py').read().split("def sided")[0])
import random
rnd=random.Random(2)
for _ in range(8):
    ns=[rnd.choice([1,2,3]) for _ in range(rnd.randint(1,5))]
    X=1;Z=0
    for t,nn in enumerate(ns): X,Z=(nn+1)*X+(nn if t%2 else 0),(nn+1)*Z+(0 if t%2 else nn)
    Pi=1
    for nn in ns: Pi*=nn+1
    vals={k:h_exact(ns,u) for k,u in (('e1',(1,0)),('e2',(0,1)),('-e1',(-1,0)),('-e2',(0,-1)),('11',(1,1)),('-1-1',(-1,-1)))}
    print(ns,'t par',(len(ns)-1)%2,'X',X,'Z',Z,'Pi',Pi,{k:int(v) for k,v in vals.items()})
