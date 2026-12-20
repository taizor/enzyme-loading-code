# Faster triangle search: substituted U parts as sympy Poly in (B,C,V); cached cross products per triangle.
import json, sympy as sp, itertools, numpy as np, sys, time
b,c,W,B,C,V=sp.symbols('b c W B C V'); d=json.load(open('ucone.json')); h=json.load(open('hull2.json'))
ffs=set(h['ffU']); HV=h['hullNF']
lo,hi=int(sys.argv[1]),int(sys.argv[2]); out=sys.argv[3]
Us=[[sp.sympify(t) for t in u] for u in d['U']]
sub={b:1+B,c:1+C,W:8*(1+B)+5*(1+B)*(1+C)-1+V}
PC={}
def P(i):
    if i not in PC: PC[i]=[sp.Poly(sp.expand(x.subs(sub)),B,C,V) for x in Us[i]]
    return PC[i]
def sgn(q):
    if q.is_zero: return 0
    co=q.coeffs()
    if all(x>=0 for x in co): return 1
    if all(x<=0 for x in co): return -1
    return None
def cross(a,e): return [a[1]*e[2]-a[2]*e[1], a[2]*e[0]-a[0]*e[2], a[0]*e[1]-a[1]*e[0]]
def dot(a,x): return a[0]*x[0]+a[1]*x[1]+a[2]*x[2]
F=sp.lambdify((b,c,W),Us)
rng=np.random.default_rng(1); S=[]
for _ in range(40):
    bb,cc=np.exp(rng.uniform(0,np.log(40),2)); S.append((bb,cc,8*bb+5*bb*cc-1+rng.exponential(rng.choice([0.2,3,30])*bb*cc)))
XS=np.array([np.array(F(*s),dtype=float) for s in S])  # (40,1716,3)
tris=list(itertools.combinations(HV,3))
TC={}
def T(tr):
    if tr not in TC:
        v=[P(j) for j in tr]; X=[cross(v[1],v[2]),cross(v[2],v[0]),cross(v[0],v[1])]
        TC[tr]=(X,sgn(dot(v[0],X[0])))
    return TC[tr]
# numeric prefilter vectorised: for each triangle, solve all samples at once
Ainv={}
for tr in tris:
    A=XS[:,list(tr),:].transpose(0,2,1)  # (40,3,3)
    dets=np.linalg.det(A)
    Ainv[tr]=None if (np.abs(dets)<1e-300).any() else np.linalg.inv(A)
targets=[i for i in range(len(Us)) if i not in ffs][lo:hi]
res={}; fail=[]; t0=time.time()
for cnt,ui in enumerate(targets):
    if ui in HV: res[ui]='vertex'; continue
    ok=None
    for tr in tris:
        Ai=Ainv[tr]
        if Ai is None: continue
        l=np.einsum('sij,sj->si',Ai,XS[:,ui,:])
        if (l< -1e-9*np.abs(l).max(axis=1,keepdims=True)).any(): continue
        X,sD=T(tr)
        if not sD: continue
        u=P(ui); good=True
        for k in range(3):
            s=sgn(dot(u,X[k]))
            if s is None or (s!=0 and s!=sD): good=False; break
        if good: ok=tr; break
    if ok: res[ui]=list(ok)
    else: fail.append(ui)
    if cnt%50==0:
        print(cnt,len(res),len(fail),round(time.time()-t0),file=sys.stderr,flush=True)
        json.dump({'res':{str(k):v for k,v in res.items()},'fail':fail,'done':cnt},open(out,'w'))
json.dump({'res':{str(k):v for k,v in res.items()},'fail':fail,'done':len(targets)},open(out,'w'))
print('range',lo,hi,'covered',len(res),'fail',len(fail),file=sys.stderr)
