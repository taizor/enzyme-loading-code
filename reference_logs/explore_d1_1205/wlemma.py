import sys, random; sys.path.insert(0,'lib')
import domains
def E(ns,p,a,b): return sum(ns[k]*domains.pr(ns,k+1,b) for k in range(a,b+1) if k%2==p)
rnd=random.Random(11); worst={}; cnt=0
for trial in range(30000):
    T=rnd.randint(5,11); ns=[rnd.choice([1,1,1,1,2,2,3,4,6,10]) for _ in range(T)]; L=T-1; c=ns[L]
    rl=domains.rule(ns)
    Xc=[ns[0]+1]
    for t in range(1,L): Xc.append((ns[t]+1)*Xc[-1]+(ns[t] if t%2 else 0))
    bl=2*domains.pr(ns,0,L-1)+(c-1)*Xc[L-1]-1 if (L-1)%2 else c*Xc[L-1]+E(ns,0,0,L-2)+c
    W1=max([b for b,d in rl]+[bl])
    for j in range(1,L-2):
        for s in range(j+1,L):
            Q3=domains.pr(ns,s+1,L-1); XL=Xc[L-1]; e3=XL-Q3*Xc[s]
            Z=XL-Q3*(Xc[s-1]-1)
            Ze=Z if (L-1)%2 else Z-1
            F=(c+1)*Ze+2*(ns[j]+1)*Xc[j-1]
            d=W1-F; cnt+=1
            k=(L-1)%2
            if k not in worst or d<worst[k][0]: worst[k]=(d,ns,j,s,W1,F)
print(cnt, worst)
