import pickle, math, sympy as sp, gzip, json
from collections import Counter
T=pickle.load(open('/tmp/w/rise2_tails.pkl','rb'))
a,b,c=sp.symbols('a b c',positive=True); W=sp.Symbol('W')
U={}
for t in T:
    if any(e!=0 for e in t[0:3]): U.setdefault(tuple(str(e) for e in t[0:3]),t[0:3])
cert=json.load(gzip.open('certificates/u_parts_cert.json.gz','rt'))
norm={}
for k,u in U.items():
    g=0
    for e in u:
        if e!=0: g=math.gcd(g,int(sp.Poly(e,a,b,c,W).content()))   # integer content (polys have integer coeffs)
    key=tuple(str(sp.expand(e/g)) for e in u)
    norm.setdefault(key,[]).append(k)
print('distinct up to a positive integer factor',len(norm),'extra (multiples)',len(U)-len(norm))
st=Counter(); mixed=0
for key,ks in norm.items():
    kinds={('crude' if cert['|'.join(k)]=='crude' else 'open' if cert['|'.join(k)]=='open' else 'base') for k in ks}
    if len(ks)>1: st['multi',tuple(sorted(kinds))]+=1
    if 'open' in kinds and len(kinds)>1: mixed+=1
print(st,'mixed open',mixed)
print('open classes',sum(1 for ks in norm.values() if any(cert['|'.join(k)]=='open' for k in ks)))
