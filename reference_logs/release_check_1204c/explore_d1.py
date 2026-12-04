import sys, time; sys.path.insert(0,'lib')
import exitd as X
t0=time.time()
cols=X.columns()
import sympy as sp, core_d as K
n,W=K.n,K.W
def posnw(e):
    Nn,Ww=sp.symbols('Nn Ww',nonnegative=True)
    e=sp.expand(sp.sympify(e).subs({n:1+Nn,W:1+Nn+Ww}))
    return e==0 or all(c>=0 for c in sp.Poly(e,Nn,Ww).coeffs())
which=sys.argv[1] if len(sys.argv)>1 else 'beta_s'
import itertools
CFS=[]
for cf in X.configs():
    if not X.feasible(cf) or cf['J1']: continue
    subs=[cf]
    if cf['PARAM']=='II' and not cf['lodd']:
        subs=[dict(cf,s2='ne0'),dict(cf,s2='ne1')]+([dict(cf,s2='empty')] if not cf['sodd'] else [])
    for c2 in subs:
        if c2['lodd'] and not c2['sodd']:
            CFS += [dict(c2,bmin=2,eps=1), dict(c2,eps=0)]
        else: CFS.append(dict(c2,eps=1))
for cf in CFS:
    q=X.quantities(cf); doms=X.all_domains(cf,q)
    res={}
    for dn in which.split(','):
        if dn not in doms: continue
        W1=doms[dn]+X.G['w']; Wf=W1-1; c=q['c']
        DW=W1+2*(q['a']+1)*q['Xjm1']; rW=DW*q['Xj']; kap=2*(q['P']-1)*rW
        XL=q['XL']
        if cf['lodd']: An,Bn=DW*W1*XL+kap, DW*W1*(XL-1)+kap
        else: An,Bn=DW*W1*(XL-1)+kap, DW*W1*XL+kap
        sh=DW*W1*(q['Xsm1']-1)*q['Q2']          # D(X_{s-1}-1) Q3, times W1^2
        extra = cf['eps']*W1*W1*q['Q2'] if cf['lodd'] else 2*q['e2']*W1*W1
        for ci,cv in cols:
            col=[X.ev(e,c,Wf) for e in cv]
            for blk in ('U','K'):
                xb=cv[0:3] if blk=='U' else cv[3:6]
                if all(e==0 for e in xb): continue
                ix=(0,1,2) if blk=='U' else (4,3,5)
                lead,oth,x2=(col[i] for i in ix)
                so=-1 if posnw(cv[ix[1]]) else 1
                if posnw(cv[ix[2]]):   # x2 >= 0: lower end
                    end=-An+sh+(extra if blk=='U' else 0)
                else:
                    end=Bn-sh-(extra if blk=='K' else 0)
                p=W1*W1*lead+so*rW*oth+x2*end
                res.setdefault(f'{ci}:{blk}',{})[dn]=X.nonneg(p)
    bad=[k for k,v in res.items() if not any(v.values())]
    print(X.label(cf),'fail',bad,f'{time.time()-t0:.0f}s',flush=True)
