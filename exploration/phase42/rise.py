# exploration only (floating point or sampling); never a premise of a Lean proof
import io,contextlib
exec(open('exploration/phase42/p5lib.py').read())
import random
random.seed(2)
def verts(X,Z,e):
    V=[(X,-Z),(Z+1,-(X-1)),(X,0),(0,X),(-Z,X),(-(X-1),Z+1),(-(X-1),0),(0,-(X-1))]
    return V if e==1 else [(-a,-b) for a,b in V]
pts=[]
for _ in range(400):
    n=random.choice([1,1,1,2,3,7,50,1000]); Z=random.choice([1,1,2,3,5,20,300,4000]); X=Z+random.choice([1,1,2,Z//3+1,Z,Z+1,2*Z]); e=random.choice([0,1])
    if X>3*Z: X=3*Z
    if X<2: X=2
    if X<Z+1: continue
    Xj=(n+1)*X+n*e; Zj=(n+1)*Z+n*(1-e); W=4*Xj+2*Zj-1+random.choice([0,0,1,5,Xj,100*Xj*Xj])
    pts.append((n,X,Z,e,float(W)))
def parts(E,n,X,Z,e,W):
    A=mat(E,n,W); U=np.array([[1,a,b] for a,b in verts(X,Z,e)])@A[1:4]
    Kv=np.array([[c,W-X,d] for c in(1,-1) for d in(X,-X)])@A[4:7]      # states 4 c,5 D1,6 D2
    Pv=np.array([[c,d,W-X] for c in(1,-1) for d in(X,-X)])@A[7:10]
    return U,Kv,Pv
def fun(R_,V,sc,hi,lo,r,b):
    a,p,k,s=b; L=r[:,a]; y=s*r[:,k]; q=r[:,18]; P=np.abs(r[:,p])
    return dict(L=L,side=R_*L-2*V*P,g1=V*(hi*L-y)+R_*L-V*P,g2=V*(lo*L+y)+R_*L-V*P,s1=V*(sc*L-y+q)+R_*L-V*P,s2=V*(sc*L+y+q)+R_*L-V*P,
      k1=q-np.abs(r[:,16]),k2=q-np.abs(r[:,17]))
fails=defaultdict(set) if 'defaultdict' in globals() else None
from collections import defaultdict
fails=defaultdict(lambda:defaultdict(int)); pairf=defaultdict(int)
for i,E in enumerate(M):
    if not lev(E,A1,A2): continue
    for n,X,Z,e,W in pts:
        Xj=(n+1)*X+n*e; Zj=(n+1)*Z+n*(1-e); R_=Xj*(Zj+1); V=W-Xj; sc=n*(X+e); hi=Xj-1+(1-e); lo=Xj-(1-e)
        U_,Kv,Pv=parts(E,n,X,Z,e,W)
        for bn,b in(('KU',(10,11,12,-1)),('PU',(14,13,15,1))):
            fu=fun(R_,V,sc,hi,lo,U_,b); fk=fun(R_,V,sc,hi,lo,Kv,b); fp=fun(R_,V,sc,hi,lo,Pv,b)
            tol=1e-9*(V*Xj*W*W+1)*0+1e-7*V
            for nm,f in(('U',fu),('K',fk),('P',fp)):
                for k,v in f.items():
                    if v.min()<-1e-9*(np.abs(v).max()+V*W): fails[(nm,k,bn)][i]+=1
            for k in('s1','s2'):
                for nm,f in(('K',fk),('P',fp)):
                    if fu[k].min()+f[k].min()<-1e-9*(np.abs(f[k]).max()+V*W): pairf[(nm,k,bn,i)]+=1
for k,v in fails.items(): print(k,len(v),dict(list(v.items())[:12]))
print('pair fails',len(pairf),list(pairf.items())[:20])
print('----')
exec(open('exploration/phase42/risesym.py').read().split("S=defaultdict(list)\nfor i,E in enumerate(L)")[0].split("maps={}")[0].replace("exec(open('exploration/phase42/p5lib.py').read())",""))
names={1:'f',2:'y1',3:'y2',4:'c',5:'D1',6:'D2',7:'p',8:'Q1',9:'Q2'}
for i in (26,28,25,29,47,54,7,46,52):
    D=defaultdict(list)
    for x,y,l in M[i]: D[(x,y)]+=l
    print(i,' | '.join(names[x]+':'+','.join(sym(D[(x,y)]) for y in(14,13,15,18)) for x in(1,2,3)),' K>',' '.join(names[x]+':'+','.join(sym(D[(x,y)]) for y in(14,13,15,18)) for x in range(4,10) if any(sym(D[(x,y)])!='0' for y in (13,14,15,18))))
for i in(26,28):
  c=0
  for n,X,Z,e,W in pts:
    Xj=(n+1)*X+n*e; Zj=(n+1)*Z+n*(1-e); R_=Xj*(Zj+1); V=W-Xj; hi=Xj-1+(1-e); lo=Xj-(1-e)
    U_,_,_=parts(M[i],n,X,Z,e,W); f=fun(R_,V,0,hi,lo,U_,(14,13,15,1))['g2']
    if f.min()<-1e-9*(np.abs(f).max()+V*W):
        c+=1; q=f.argmin()
        if c<4: print(i,(n,X,Z,e,W),verts(X,Z,e)[q],f.min()/V, f.min())
