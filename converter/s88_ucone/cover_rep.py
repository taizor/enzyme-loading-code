# Greedy minimum set of triangles: numeric feasibility for all (class, triangle), symbolic verification on demand.
import json, sys, numpy as np
sys.argv=['x','0','0','/dev/null']
exec(open('bary2.py').read().split("targets=[i for i")[0])
cone=json.load(open('coneN_rep.json'))['cone']; cls=sorted(map(int,cone))
feas={u:[] for u in cls}
for tr in tris:
    Ai=Ainv[tr]
    if Ai is None: continue
    l=np.einsum('sij,suj->sui',Ai,XS[:,cls,:])  # (40,ncls,3)
    m=np.abs(l).max(axis=2,keepdims=True)
    okm=~((l< -1e-9*m).any(axis=2).any(axis=0))
    for idx in np.nonzero(okm)[0]: feas[cls[idx]].append(tr)
VC={}
def valid(u,tr):
    if (u,tr) not in VC:
        X,sD=T(tr); g=bool(sD)
        if g:
            for k in range(3):
                s=sgn(dot(P(u),X[k]))
                if s is None or (s!=0 and s!=sD): g=False; break
        VC[(u,tr)]=g
    return VC[(u,tr)]
unc=set(cls); chosen={}
while unc:
    cnt={}
    for u in unc:
        for tr in feas[u]: cnt[tr]=cnt.get(tr,0)+1
    for tr,_ in sorted(cnt.items(), key=lambda x:-x[1]):
        got=[u for u in unc if tr in feas[u] and valid(u,tr)]
        if got:
            for u in got: chosen[u]=list(tr)
            unc-=set(got); print(len(set(map(tuple,chosen.values()))),len(unc),file=sys.stderr,flush=True); break
    else:
        print('stuck',sorted(unc)); break
json.dump({'cone':{str(u):v for u,v in chosen.items()}},open('coneG_rep.json','w'))
print('triangles',len(set(map(tuple,chosen.values()))))
