import json, sympy as sp, itertools, numpy as np, sys, time
b,c,W,B,C,V=sp.symbols('b c W B C V'); d=json.load(open('ucone.json')); h=json.load(open('hull2.json'))
ffs=set(h['ffU']); HV=h['hullNF']
Us=[[sp.sympify(t) for t in u] for u in d['U']]
sub={b:1+B,c:1+C,W:8*(1+B)+5*(1+B)*(1+C)-1+V}
def sgn(p):
    if p==0: return 0
    q=sp.Poly(sp.expand(p.subs(sub)),B,C,V); co=q.coeffs()
    if all(x>=0 for x in co): return 1
    if all(x<=0 for x in co): return -1
    return None
F=sp.lambdify((b,c,W),Us)
rng=np.random.default_rng(1); S=[]
for _ in range(40):
    bb,cc=np.exp(rng.uniform(0,np.log(40),2)); S.append((bb,cc,8*bb+5*bb*cc-1+rng.exponential(rng.choice([0.2,3,30])*bb*cc)))
XS=[np.array(F(*s),dtype=float) for s in S]
tris=list(itertools.combinations(HV,3))
detc={}
def det3(cols): return sp.expand(sp.Matrix(cols).T.det())
res={}; t0=time.time(); fail=[]
targets=[i for i in range(len(Us)) if i not in ffs]
for cnt,ui in enumerate(targets):
    if ui in HV: res[ui]=('vertex',); continue
    ok=None
    for tr in tris:
        good=True
        for X in XS:
            A=X[list(tr)].T
            try: l=np.linalg.solve(A,X[ui])
            except np.linalg.LinAlgError: good=False; break
            if (l< -1e-9*np.abs(l).max()).any(): good=False; break
        if not good: continue
        if tr not in detc:
            D=det3([Us[k] for k in tr]); detc[tr]=(D,sgn(D))
        D,sD=detc[tr]
        if not sD: continue
        sig=[]
        for k in range(3):
            cols=[Us[j] for j in tr]; cols[k]=Us[ui]; Nk=det3(cols); s=sgn(Nk)
            if s is None or (s!=0 and s!=sD): sig=None; break
        if sig is None: continue
        ok=tr; break
    if ok: res[ui]=ok
    else: fail.append(ui)
    if cnt%100==0: print(cnt,len(res),len(fail),round(time.time()-t0),file=sys.stderr,flush=True)
print('targets',len(targets),'covered',len(res),'fail',len(fail))
json.dump({'res':{str(k):v for k,v in res.items()},'fail':fail},open('bary.json','w'))
