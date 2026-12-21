import json, sympy as sp, collections
b,c,W,B,C,V=sp.symbols('b c W B C V'); d=json.load(open('ucone.json')); cm=json.load(open('coneG_rep.json'))
Us=[[sp.sympify(t) for t in u] for u in d['U']]
sub={b:1+B,c:1+C,W:8*(1+B)+5*(1+B)*(1+C)-1+V}
tri=sorted(set(tuple(v) for v in cm['cone'].values()))
tidx={t:i for i,t in enumerate(tri)}
def enc(p):
    P=sp.Poly(sp.expand(p),B,C,V); out=[]
    for (i,j,l),co in sorted(P.terms(), key=lambda x: x[0][0]+16*x[0][1]+256*x[0][2]):
        assert i<16 and j<16 and l<16
        co=int(co); z=2*abs(co)+(1 if co<0 else 0); out.append(z*4096+i+16*j+256*l)
    return out
cross_data=[]; signs=[]
for t in tri:
    v=[[sp.expand(x.subs(sub)) for x in Us[j]] for j in t]
    cr=lambda a,b_: [a[1]*b_[2]-a[2]*b_[1], a[2]*b_[0]-a[0]*b_[2], a[0]*b_[1]-a[1]*b_[0]]
    X=[cr(v[1],v[2]),cr(v[2],v[0]),cr(v[0],v[1])]
    D=sp.expand(sum(v[0][i]*X[0][i] for i in range(3)))
    co=sp.Poly(D,B,C,V).coeffs(); sg=1 if all(x>=0 for x in co) else -1
    signs.append(sg); cross_data.append([[enc(X[k][i]) for i in range(3)] for k in range(3)])
entries=sorted((int(k),tidx[tuple(v)]) for k,v in cm['cone'].items())
json.dump({'triples':tri,'signs':signs,'cross':cross_data,'entries':entries},open('cross.json','w'))
print(len(tri), sum(len(p) for t in cross_data for X in t for p in X))
