exec(open('/tmp/w/u_exact.py').read().split("def sided")[0])
import random
rnd=random.Random(7)
st={}
for _ in range(4000):
    ns=[rnd.choice([1,1,2,3,5,9]) for _ in range(rnd.randint(1,7))]
    X=1;Z=0;Pi=1
    for t,nn in enumerate(ns): X,Z=(nn+1)*X+(nn if t%2 else 0),(nn+1)*Z+(0 if t%2 else nn); Pi*=nn+1
    par=(len(ns)-1)%2
    p=h_exact(ns,(1,1)); q=h_exact(ns,(-1,-1))
    D=X-Z
    for key,val in ((('p',par),p),(('q',par),q)):
        r=st.setdefault(key,[10**9,-10**9,10**9,-10**9])
        r[0]=min(r[0],val-D); r[1]=max(r[1],val-D); r[2]=min(r[2],(Pi-1)-val); r[3]=max(r[3],float(val)/Pi)
for k,v in sorted(st.items()): print(k,'val-D in',v[0],v[1],' (Pi-1)-val min',v[2],' max val/Pi',round(v[3],3))
