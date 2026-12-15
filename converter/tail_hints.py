import json, re, sys, itertools
R='/tmp/v231/x/enzyme-loading-code-v2.31/review/research/'
db=json.load(open(R+'TIER_LETTER_DATABASE.json'))
src=open('/home/claude/lean-phase01/EnzymeLoadingLean/ConeCertData.lean').read()
def gl(name):
    m=re.search(r'def '+name+r' : List Nat := \[([^\]]*)\]',src); return [int(x) for x in m.group(1).split(',')]
gens={'mid':set(gl('midGens')),'last':set(gl('lastGens'))}
lev=lambda s:int(s[0])+int(s[1])+int(s[2])
STATES=['000000','001001','001100','001010','100001','100100','100010','010001','010100','010010']
# state index of Lean ordering: use TierDB order via bits strings -> need mapping; Lean stateList order used in Tails: x in 1..9 (level1), m in 10..18
# get Lean state list order from Transfer20 comments: reconstruct from DB entries? use converter mapping
import importlib.util, sys as _s
_s.path.insert(0,'/tmp/v231/x/enzyme-loading-code-v2.31/review/lib')
import core_d
ST=['000000']+list(core_d.L1)+list(core_d.L2)+['111111']; idx={s:i for i,s in enumerate(ST)}
def P(tl): # dict (db,dW)->c in n,W
    d={}
    for a,dn,k in tl: d[(dn,a)]=d.get((dn,a),0)+k
    return d
def entry(L,si,so):
    for a,b,tl in L['entries']:
        if idx[a]==si and idx[b]==so: return P(tl)
    return {}
rises=[i for i,r in enumerate(db['types']['mid']) if i in gens['mid'] and any(lev(a)==1 and lev(b)==2 for a,b,_ in r['entries'])]
lasts=[j for j,r in enumerate(db['types']['last']) if j in gens['last'] and any(lev(a)==2 and idx[b]==19 for a,b,_ in r['entries'])]
print(len(rises),len(lasts))
lev2=list(range(10,19))
def tail(i,j):
    Rl=db['types']['mid'][i]; El=db['types']['last'][j]
    out=[]
    for x in range(1,10):
        acc={}
        for m in lev2:
            A=entry(Rl,x,m); B=entry(El,m,19)
            for (db1,w1),c1 in A.items():
                for (dc,w2),c2 in B.items():
                    k=(db1,dc,w1+w2); acc[k]=acc.get(k,0)+c1*c2
        acc={k:v for k,v in acc.items() if v}
        out.append(tuple(sorted(acc.items())))
    return tuple(out)
pt=(3,5,11)
def ev(c): return sum(v*pt[0]**k[0]*pt[1]**k[1]*pt[2]**k[2] for k,v in c)
T={}
maxdeg=0
for r,i in enumerate(rises):
    for e,j in enumerate(lasts):
        t=tail(i,j); T[(r,e)]=t
        for c in t:
            for k,v in c: maxdeg=max(maxdeg,k[0],k[1],k[2])
print('maxdeg',maxdeg)
nz=[p for p in T if any(T[p])]
cls={};reps=[]
for p in sorted(T):
    t=T[p]
    if not any(t): continue
    if t not in cls: cls[t]=len(reps); reps.append(p)
fps=[tuple(ev(c) for c in t) for t in (T[p] for p in reps)]
print('nonzero',len(nz),'classes',len(reps),'fp distinct',len(set(fps)), 'zero fp', sum(1 for f in fps if not any(f)))
U={};uR=[]
for k,p in enumerate(reps):
    u=T[p][:3]
    if any(u) and u not in U: U[u]=len(uR); uR.append(k)
ufp=[tuple(ev(c) for c in T[reps[k]][:3]) for k in uR]
print('U',len(uR),len(set(ufp)),sum(1 for f in ufp if not any(f)))
KP={};kpR=[]
for k,p in enumerate(reps):
    for part in (0,1):
        row=T[p][3+3*part:6+3*part]
        if any(row) and row not in KP: KP[row]=len(kpR); kpR.append((k,part))
kpfp=[tuple(ev(c) for c in T[reps[k]][3+3*pa:6+3*pa]) for k,pa in kpR]
Kset=set(T[p][3:6] for p in reps if any(T[p][3:6])); Pset=set(T[p][6:9] for p in reps if any(T[p][6:9]))
print('KP',len(kpR),len(set(kpfp)),'K',len(Kset),'P',len(Pset),'K==P',Kset==Pset)
import pickle; pickle.dump(dict(rises=rises,lasts=lasts,T=T,reps=reps,cls=cls,uR=uR,U=U,kpR=kpR,KP=KP,ST=ST),open('tails.pkl','wb'))
