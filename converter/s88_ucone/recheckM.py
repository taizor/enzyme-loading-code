import json, sympy as sp, sys, itertools
b,c,W,B,C,Xq,R,V=sp.symbols('b c W B C Xq R V'); d=json.load(open('ucone.json')); r=json.load(open('bary.json')); h=json.load(open('hull2.json'))
Us=[[sp.sympify(t) for t in u] for u in d['U']]
P=4+2*Xq+R; X=5+3*Xq+R; sub={b:1+B,c:1+C,W:2*(1+B)*P+(1+B)*(1+C)*X-1+V}
Um=[[sp.Poly(sp.expand(t.subs(sub)),B,C,Xq,R,V) for t in u] for u in Us]
def det3(cols):
    (a,b_,c_),(d_,e,f),(g,hh,i)=cols
    return a*(e*i-f*hh)-b_*(d_*i-f*g)+c_*(d_*hh-e*g)
def sgn(p,strict=False):
    co=p.coeffs()
    if p.is_zero: return 0
    const=p.coeff_monomial(1)
    if all(x>=0 for x in co): return 1 if (not strict or const>0) else None
    if all(x<=0 for x in co): return -1 if (not strict or const<0) else None
    return None
ffs=set(h['ffU']); HV=h['hullNF']
res={}; bad=[]
def check(ui,tr):
    D=det3([Um[j] for j in tr]); sD=sgn(D,True)
    if sD is None: return False
    for k in range(3):
        cols=[Um[j] for j in tr]; cols[k]=Um[ui]; s=sgn(det3(cols))
        if s is None or (s!=0 and s!=sD): return False
    return True
items=[(int(k),v) for k,v in r['res'].items() if v[0]!='vertex']
for cnt,(ui,tr) in enumerate(items):
    if check(ui,tr): res[ui]=tr
    else: bad.append(ui)
    if cnt%300==0: print(cnt,len(bad),file=sys.stderr,flush=True)
print('cone ok',len(res),'bad',len(bad),bad)
json.dump({'cone':{str(k):v for k,v in res.items()},'bad':bad,'fail0':r['fail'],'vertices':HV,'ff':sorted(ffs)},open('coneM.json','w'))
