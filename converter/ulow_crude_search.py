import pickle,sympy as sp,time,collections,sys
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leandata
# Phase 11 (A3): inputs read from the repository's Lean data (no temporary files).  Run from the repository root;
# outputs are written to the current directory.
_R = leandata.Repo(os.environ.get('EL_REPO', '.'))
import sympy as _sp
_b, _c, _W = _sp.symbols('b c W')
ustr = ['|'.join(str(_sp.expand(leandata.kpoly_sympy(p, _b, _c, _W))) for p in _R.upart(u)) for u in range(1716)]
mode = [['base', 'split', 'base4', 'vertex', 'firstfam'][m] for m in _R.modes]

b,c,W=sp.symbols('b c W'); B,C,Xq,R,V=sp.symbols('B C Xq R V')
bb=1+B; cc=1+C; P=Xq+R+2; X=P+Xq
Wsub=2*bb*P+bb*cc*X-1+V
VS=(B,C,Xq,R,V)
def S(e): return sp.expand(e.subs({b:bb,c:cc,W:Wsub},simultaneous=True))
def nn(e): p=sp.Poly(e,*VS); return all(co>=0 for co in p.coeffs()), len(p.terms())
res=collections.Counter(); t0=time.time(); passed=[]; mx=0
lo=int(sys.argv[1]); hi=int(sys.argv[2])
for i in range(lo,min(hi,len(ustr))):
    sf,s1,s2=(S(sp.sympify(x,locals={'b':b,'c':c,'W':W})) for x in ustr[i].split('|'))
    ok=True
    for a1 in (1,-1):
        for a2 in (1,-1):
            o,nt=nn(sp.expand(sf+a1*X*s1+a2*X*s2)); mx=max(mx,nt); ok=ok and o
            if not ok: break
        if not ok: break
    res[(mode[i],ok)]+=1
    if ok: passed.append(i)
print(time.time()-t0, mx); print(sorted(res.items()))
pickle.dump(passed,open(f'crude2_{lo}.pkl','wb'))
