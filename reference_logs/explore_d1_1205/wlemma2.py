import sys, random, math; sys.path.insert(0,'lib')
from fractions import Fraction as Fr
import domains
def E(ns,p,a,b): return sum(ns[k]*domains.pr(ns,k+1,b) for k in range(a,b+1) if k%2==p)
rnd=random.Random(12); bad=0; cnt=0; tight=[]; need=[]
for trial in range(20000):
    T=rnd.randint(5,11); ns=[rnd.choice([1,1,1,1,2,2,3,4,6,10]) for _ in range(T)]; L=T-1; c=ns[L]
    rl=domains.rule(ns)
    Xc=[ns[0]+1]
    for t in range(1,L): Xc.append((ns[t]+1)*Xc[-1]+(ns[t] if t%2 else 0))
    bl=2*domains.pr(ns,0,L-1)+(c-1)*Xc[L-1]-1 if (L-1)%2 else c*Xc[L-1]+E(ns,0,0,L-2)+c
    W1=max([b for b,d in rl]+[bl])
    for j in range(1,L-2):
        a=ns[j]; Xm=Xc[j-1]; Xj=Xc[j]; P=domains.pr(ns,j+1,L-1)
        for s in range(j+1,L):
            Q3=domains.pr(ns,s+1,L-1); XL=Xc[L-1]
            Z=XL-Q3*(Xc[s-1]-1); Zp=Z if (L-1)%2 else Z-1
            F=(c+1)*Zp+2*(a+1)*Xm; w=W1-F
            D=1+Fr(2*(a+1)*Xm,W1); K=2*(c+1)*(P-1)+c
            e3=XL-Q3*Xc[s]
            Dl=(c+1)*((1 if (s%2 or ns[s]>=2) else 0)*Q3 if (L-1)%2 else 2*e3)
            F0=F; D0=1+Fr(2*(a+1)*Xm,F0)
            G0=(2*(a+1)*Xm+Dl)*F0-2*(c+1)*(a+1)*Xm*Zp-K*D0*Xj
            G=G0
            if G0<0:
                # needed w: smallest w with G(w)>=0 (G increasing); compare with actual w
                lo,hi=Fr(0),Fr(10**6)
                for _ in range(60):
                    mid=(lo+hi)/2; W1m=F+mid; Dm=1+Fr(2*(a+1)*Xm,W1m)
                    if (2*(a+1)*Xm+mid+Dl)*W1m-2*(c+1)*(a+1)*Xm*Zp-K*Dm*Xj>=0: hi=mid
                    else: lo=mid
                need.append((float(hi),w,ns,j,s,P))
            cnt+=1
            if G<0: bad+=1
            tight.append((float(G/W1**2),ns,j,s,w,Dl))
print(cnt,'G0<0:',bad, len(need)); need.sort(key=lambda t:-t[0]); print('max needed w',need[:5]); print('min actual w among G0<0', min(need,key=lambda t:t[1]) if need else None); print('max need/actual', max((t[0]/max(t[1],1e-9),t) for t in need) if need else None)
