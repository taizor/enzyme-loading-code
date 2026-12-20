"""Phase 18 exploration: the U parts of the S88 tails (144 rise generators x 33 last columns) and the cone they span."""
import json, sys, collections, itertools
import sympy as sp, numpy as np
from scipy.spatial import ConvexHull
DB=sys.argv[1] if len(sys.argv) > 1 else '../../../enzyme-loading-code/review/research/TIER_LETTER_DATABASE.json'
db=json.load(open(DB))
L1=['001001','001100','001010','100001','100100','100010','010001','010100','010010']
RP=['101','011','110']; ST=['000000']+L1+[a+b for a in RP for b in RP]+['111111']; IDX={s:i for i,s in enumerate(ST)}
lev=lambda s:int(s[0])+int(s[1])+int(s[2])
n,W,b,c=sp.symbols('n W b c')
def mat(r):
    d=collections.defaultdict(lambda: sp.Integer(0))
    for x,y,t in r['entries']: d[(IDX[x],IDX[y])]+=sp.expand(sum(cc*W**a*n**e for a,e,cc in t))
    return d
rise=[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,77,78,79,80,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646]
last=[165,167,168,170,171,172,173,174,175,176,179,180,181,182,183,184,245,246,247,248,249,250,251,252,254,255,256,261,262,263,264,265,266]
LV2=[i for i,s in enumerate(ST) if lev(s)==2]
M={i:mat(db['types']['mid'][i]) for i in rise}; E={j:mat(db['types']['last'][j]) for j in last}
tails={}
for i in rise:
    for j in last:
        t=tuple(sp.expand(sum(M[i][(x,k)].subs(n,b)*E[j][(k,19)].subs(n,c) for k in LV2)) for x in range(1,10))
        if any(t): tails[(i,j)]=t
Ud={}
for k,t in tails.items():
    if any(t[:3]): Ud.setdefault(t[:3],[]).append(k)
Us=list(Ud)
print('nonzero tails',len(tails),'distinct U parts',len(Us),file=sys.stderr)
F=sp.lambdify((b,c,W),[list(u) for u in Us])
S=[(bb,cc,WW) for bb in (1,2,3,6) for cc in (1,2,5) for WW in (4*bb*cc+3, 20*bb*cc, 200*bb*cc)]
union=set()
for s in S:
    X=np.array(F(*s),dtype=float); assert (X[:,0]>0).all()
    union|=set(int(v) for v in ConvexHull(X[:,1:]/X[:,0:1]).vertices)
print('hull vertex union',len(union),file=sys.stderr)
json.dump({'U':[[str(x) for x in u] for u in Us],'pairs':[Ud[u] for u in Us],'hull':sorted(union)},open('ucone.json','w'))
