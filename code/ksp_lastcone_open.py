from prefix_loader import prefix_src
import sys; sys.path.insert(0, '.')
import sys, pickle, numpy as np, sympy as sp
sys.argv=['x','1']
src=prefix_src('ksp_lastcone.py', 'GEN = set()')
for lev,k in ((1,118),(2,31)):
    sys.argv=['x',str(lev)]; g={}; exec(src,g)
    COLS,PROV,num,samples=g['COLS'],g['PROV'],g['num'],g['samples']
    D=pickle.load(open(f'ksp_lastcone_{lev}.pkl','rb')); G=[c for _,c in D['gen']]
    print('level',lev,'open column',k,PROV[k],{i:sp.factor(e) for i,e in COLS[k].items()})
    from scipy.optimize import linprog
    for smp in samples:
        A=np.array([[float(sp.sympify(c.get(j,0)).subs({g['n']:smp[0],g['W']:smp[1]})) for j in range(len(g['ST']))] for c in G]).T
        b=num(k,*smp)
        r=linprog(np.zeros(len(G)),A_eq=A,b_eq=b,bounds=(0,None),method='highs')
        if r.status!=0: print('   not in cone at',smp)
print('--- exact attempt')
for lev,k in ((1,118),(2,31)):
    sys.argv=['x',str(lev)]; g={}; exec(src,g)
    COLS,num,samples,n,W=g['COLS'],g['num'],g['samples'],g['n'],g['W']
    D=pickle.load(open(f'ksp_lastcone_{lev}.pkl','rb')); G=[c for _,c in D['gen']]
    found=set()
    for smp in samples:
        A=np.array([[float(sp.sympify(c.get(j,0)).subs({n:smp[0],W:smp[1]})) for j in range(len(g['ST']))] for c in G]).T
        b=num(k,*smp)
        for seed in range(4):
            r=linprog(np.random.default_rng(seed).random(len(G)),A_eq=A,b_eq=b,bounds=(0,None),method='highs-ds')
            if r.status!=0: continue
            sup=tuple(np.where(r.x>1e-10)[0])
            if sup in found: continue
            found.add(sup)
            rows=sorted(set().union(*[G[j].keys() for j in sup])|set(COLS[k].keys()))
            M=sp.Matrix([[G[j].get(rr,0) for j in sup] for rr in rows]); rhs=sp.Matrix([COLS[k].get(rr,0) for rr in rows])
            sol=sp.linsolve((M,rhs),*sp.symbols(f'c0:{len(sup)}'))
            if not sol: continue
            sol=list(sol)[0]
            print(lev,k,'support',sup,'coeffs',[sp.factor(x) for x in sol])
        if len(found)>3: break
print('--- verify chosen representations')
for lev,k,sup,co in ((1,118,(20,32,36),'1/3,1/3,1/3'),(2,31,(0,14,24),'2*W*n/(2*W*n+W+n+1),2*W*n/(2*W*n+W+n+1),(W-n+1)/(2*W*n+W+n+1)')):
    sys.argv=['x',str(lev)]; g={}; exec(src,g); n,W=g['n'],g['W']
    D=pickle.load(open(f'ksp_lastcone_{lev}.pkl','rb')); G=[c for _,c in D['gen']]
    cs=[sp.sympify(x,locals={'W':W,'n':n}) for x in co.split(',')]
    keys=set(g['COLS'][k])|set().union(*[G[j].keys() for j in sup])
    ok=all(sp.simplify(sum(c*G[j].get(r,0) for c,j in zip(cs,sup))-g['COLS'][k].get(r,0))==0 for r in keys)
    print('level',lev,'column',k,'= sum of generators',sup,'with coefficients',cs,':',ok)
