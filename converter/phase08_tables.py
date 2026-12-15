import pickle, sympy as sp, sys, csv
O=sys.argv[1]
d=pickle.load(open('tails.pkl','rb')); T=d['T']; reps=d['reps']; cls=d['cls']; U=d['U']
u=pickle.load(open('upart.pkl','rb')); mode=u['mode']; ustr=u['ustr']
W,b,c=sp.symbols('W b c')
def ts(poly): return str(sp.expand(sum(co*b**k[0]*c**k[1]*W**k[2] for k,co in poly)))
Kc={}; kR=[]
for k,p in enumerate(reps):
    row=T[p][3:6]
    if any(row) and row not in Kc: Kc[row]=len(kR); kR.append(k)
def kof(p):
    row=T[p][3:6]; return Kc[row]+1 if any(row) else 0
def pof(p):
    pr=(T[p][6],T[p][8],T[p][7]); return Kc[pr]+1 if any(pr) else 0
with open(O+'/TAIL_PAIR_MAP.tsv','w') as f:
    f.write('rise_index\tlast_index\trise_generator\tlast_column\ttail_class\tu_class\tk_row\tp_row_as_k_mirror\tu_family\n')
    for r,rg in enumerate(d['rises']):
        for e,lc in enumerate(d['lasts']):
            t=T[(r,e)]
            if not any(t): f.write(f'{r}\t{e}\t{rg}\t{lc}\t0\t0\t0\t0\t-\n'); continue
            k=cls[t]+1; uu=U[t[:3]]+1 if any(t[:3]) else 0
            f.write(f'{r}\t{e}\t{rg}\t{lc}\t{k}\t{uu}\t{kof((r,e))}\t{pof((r,e))}\t{mode[uu-1] if uu else "-"}\n')
with open(O+'/U_PARTITION.tsv','w') as f:
    f.write('u_class\trep_tail_class\tfamily\tlean_label_code\tU_part (b, c, W; components 1..3 of the tail)\n')
    code={'base':0,'split':1,'base4':2,'vertex':3,'firstfam':4}
    for i,us in enumerate(ustr):
        f.write(f'{i+1}\t{d["uR"][i]+1}\t{mode[i]}\t{code[mode[i]]}\t{us}\n')
with open(O+'/KP_ROW_MAP.tsv','w') as f:
    f.write('k_row\trep_tail_class\tK_row (b, c, W; components 4..6)\tclasses_using_as_K\tclasses_using_as_P_mirror\n')
    uk=[0]*len(kR); up=[0]*len(kR)
    for p in reps:
        a=kof(p); q=pof(p)
        if a: uk[a-1]+=1
        if q: up[q-1]+=1
    for i,k in enumerate(kR):
        f.write(f'{i+1}\t{k+1}\t{"|".join(ts(x) for x in T[reps[k]][3:6])}\t{uk[i]}\t{up[i]}\n')
    print('K rows',len(kR),'unused as K',uk.count(0),'unused as P',up.count(0), 'unused both', sum(1 for i in range(len(kR)) if uk[i]==0 and up[i]==0))
