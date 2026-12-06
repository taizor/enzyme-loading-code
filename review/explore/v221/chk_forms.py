import sys, random; sys.path.insert(0,'lib')
import h1, domains, uparts as U, sympy as sp
rnd=random.Random(5); bad=0; n=0
for _ in range(300):
    L=rnd.randint(3,9); ns=[rnd.randint(1,4) for _ in range(L+1)]; T=L-3
    P=h1.Path([('t',x-1) for x in ns]); be,de=P.forms()['L']; be=int(sp.sympify(be)); de=int(sp.sympify(de))
    pr=lambda i,j: domains.pr(ns,i,j)
    S0=sum(ns[j]*pr(j+1,T) for j in range(1,T+1) if j%2==1); S1=sum(ns[j]*pr(j+1,T) for j in range(1,T+1) if j%2==0)
    pt=[ns[L-2]-1,ns[L-1]-1,ns[L]-1,ns[0]-1,S0,S1,0]
    f=U.forms(1+U.A,1+U.B,1+U.C,T%2)
    def evp(p):
        r=0
        for m,co in zip(p.monoms(),p.coeffs()):
            t=co
            for e,x in zip(m,pt): t*=x**e
            r+=t
        return r
    rl=domains.rule(ns)
    ok = evp(f['beta']['L-1'])==rl[L-1][0] and evp(f['beta']['L-2'])==rl[L-2][0] and evp(f['beta']['0'])==rl[0][0] and evp(f['dL1'])==rl[L-1][1]
    okL = evp(f['beta']['L'])==be and evp(f['beta']['L']-f['bmd'])==de
    Xp=pr(0,T)+S0; okX = (T<0) or True
    n+=1
    if not (ok and okL): bad+=1; print(ns, ok, okL, evp(f['beta']['L']), be, evp(f['beta']['L']-f['bmd']), de) if bad<6 else None
print('checked',n,'bad',bad)
