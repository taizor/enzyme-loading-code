# exploration only (floating point or sampling); never a premise of a Lean proof
exec(open('exploration/phase42/p5lib.py').read())
from collections import defaultdict
def sym(l):
    d=defaultdict(int)
    for c in l:
        r=c>>56; m=r>>1
        if r&1: m=-m
        d[(c&255,(c>>8)&255)]+=m
    def mon(a,b): return ('n'+(str(a) if a>1 else '') if a else '')+('W'+(str(b) if b>1 else '') if b else '')
    return '+'.join(f"{v}{mon(*k)}" for k,v in sorted(d.items(),key=lambda t:(-t[0][1],-t[0][0])) if v).replace('+-','-') or '0'
names={1:'f',2:'y1',3:'y2',4:'c',5:'D1',6:'D2',7:'p',8:'Q1',9:'Q2',10:'KUk',11:'KUp',12:'KUkp',13:'PUk',14:'PUp',15:'PUkp',16:'KPk',17:'KPp',18:'KPkp'}
maps={}
def show(bs,bt,Es):
    S=defaultdict(list)
    for i,E in enumerate(Es):
        D=defaultdict(list)
        for x,y,l in E: D[(x,y)]+=l
        k=tuple(tuple(sym(D[(x,y)]) for y in bt) for x in bs)
        if any(z!='0' for r in k for z in r): S[k].append(i)
    return S
S=defaultdict(list)
for i,E in enumerate(L):
    D=defaultdict(list)
    for x,y,l in E: D[x]+=l
    k=tuple(sym(D[x]) for x in range(10,19))
    if any(z!='0' for z in k): S[k].append(i)
print(len(S))
for k,v in S.items(): print(v,'KU',k[0:3],'PU',k[3:6],'KP',k[6:])
