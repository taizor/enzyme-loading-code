import random
from fractions import Fraction as Fr
H0=lambda n:[(0,0),(0,1),(n,1-n),(-n,n+1),(n+1,-n),(n,-n),(1-n,n),(-n,n),(1,0)]
HD0=lambda n:[(0,0),(n,-n),(-n,n)]   # first letters with f=1 and no K/P: 001,006,008
X=lambda n:[(0,n,-n),(-n,0,-n),(0,-n,n),(n,0,n),(-n,-n,0),(n,n,0),(0,0,0)]
C0=lambda n:[(n-1,0,n),(n-1,n,0),(-n-1,0,-n),(-n-1,-n,0),(-1,n,-n),(-1,-n,n),(-1,0,0)]
def run(ns,d):
    """returns lists h_t(d),h_t(-d),G_t(d),G_t(-d) by full recursion (exact max over letters)"""
    n=ns[0]; dot=lambda y,e:y[0]*e[0]+y[1]*e[1]
    hp=max(dot(y,d) for y in H0(n)); hm=max(-dot(y,d) for y in H0(n))
    gp=max(dot(y,d) for y in HD0(n)); gm=max(-dot(y,d) for y in HD0(n))
    out=[(hp,hm,gp,gm)]
    md=(-d[0],-d[1])
    for n in ns[1:]:
        def step(hpos,hneg,gpos,gneg,e):
            best=None
            for g,a,b in X(n):
                v=(g*hpos if g>=0 else -g*hneg)+a*e[0]+b*e[1]; best=v if best is None else max(best,v)
            hb=None
            for g,a,b in X(n)+C0(n):
                v=(g*hpos if g>=0 else -g*hneg)+a*e[0]+b*e[1]; hb=v if hb is None else max(hb,v)
            gb=best
            for g,a,b in C0(n):
                v=(g*gpos if g>=0 else -g*gneg)+a*e[0]+b*e[1]; gb=max(gb,v)
            return hb,gb
        # NB: full h uses all middle letters; C1/FC letters have same U action as listed kinds; include them
        def hstep(hpos,hneg,e):
            best=None
            for g,a,b in ALL(n):
                v=(g*hpos if g>=0 else -g*hneg)+a*e[0]+b*e[1]; best=v if best is None else max(best,v)
            return best
        nhp=hstep(hp,hm,d); nhm=hstep(hm,hp,md)
        _,ngp=step(hp,hm,gp,gm,d); _,ngm=step(hm,hp,gm,gp,md)
        hp,hm,gp,gm=nhp,nhm,ngp,ngm; out.append((hp,hm,gp,gm))
    return out
def ALL(n):
    return X(n)+C0(n)+[(-n,-n,1),(n,n,1),(0,0,1),(0,n,1-n),(-n,0,1-n),(0,-n,n+1),(n,0,n+1),
                       (-n,1,-n),(0,n+1,-n),(n,1,n),(0,1-n,n),(0,1,0),(-n,1-n,0),(n,n+1,0)]
rnd=random.Random(1); worst={}
for _ in range(4000):
    T=rnd.randint(0,8); ns=[rnd.randint(1,5) for _ in range(T+1)]
    M=rnd.randint(1,30); m=rnd.randint(0,M); w=(M,m) if rnd.random()<.5 else (m,M)
    o=run(ns,w)
    Xv,Zv,Pi=ns[0]+1,ns[0],ns[0]+1; XS=[(Xv,Zv,Pi)]
    for t,n in enumerate(ns[1:],1):
        Xv,Zv,Pi=(n+1)*Xv+(n if t%2 else 0),(n+1)*Zv+(0 if t%2 else n),Pi*(n+1); XS.append((Xv,Zv,Pi))
    for t,(hp,hm,gp,gm) in enumerate(o):
        Xv,Zv,Pi=XS[t]
        # candidate: G_t(-w) <= (X_t-1-[t odd]) M ; also record slack vs h bounds
        r1=(Xv-1-(t%2))*M-gm
        key=('old',t%2, t==0)
        worst[key]=min(worst.get(key,10**9), r1)
        # candidate 2: G_t(-w) <= h_t(-w) - (something)
        worst[('h-gm',t%2,t==0)]=min(worst.get(('h-gm',t%2,t==0),10**9), hm-gm)
        worst[('h-gm-2M',t%2,t==0)]=min(worst.get(('h-gm-2M',t%2,t==0),10**9), hm-gm-(M if t>=1 else 0))
print(worst)
worst2={}
for _ in range(6000):
    T=rnd.randint(0,9); ns=[rnd.randint(1,6) for _ in range(T+1)]
    M=rnd.randint(1,40); m=rnd.randint(0,M); w=(M,m) if rnd.random()<.5 else (m,M)
    o=run(ns,w); Xv=ns[0]+1; XS=[Xv]
    for t,n in enumerate(ns[1:],1): Xv=(n+1)*Xv+(n if t%2 else 0); XS.append(Xv)
    for t,(hp,hm,gp,gm) in enumerate(o):
        k=(t%2,t==0); Xv=XS[t]
        worst2[('G(w)<=(X-1)M',)+k]=min(worst2.get(('G(w)<=(X-1)M',)+k,10**9),(Xv-1)*M-gp)
        worst2[('G(-w)<=(X-1-odd)M',)+k]=min(worst2.get(('G(-w)<=(X-1-odd)M',)+k,10**9),(Xv-1-t%2)*M-gm)
print(worst2)
