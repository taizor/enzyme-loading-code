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

passed=set(pickle.load(open('crude2_0.pkl','rb')))
b,c,W=sp.symbols('b c W'); B,C,Xq,R,V=sp.symbols('B C Xq R V')
bb=1+B; cc=1+C; P=Xq+R+2; X=P+Xq; Z=R+1
Wsub=2*bb*P+bb*cc*X-1+V
VS=(B,C,Xq,R,V)
def S(e): return sp.expand(e.subs({b:bb,c:cc,W:Wsub},simultaneous=True))
def nn(e): p=sp.Poly(e,*VS); return all(co>=0 for co in p.coeffs()), len(p.terms())
res=collections.Counter(); t0=time.time(); sp_pass=[]; mx=0
for i in range(len(ustr)):
    if i in passed or mode[i] in ('firstfam',): continue
    sf,s1,s2=(S(sp.sympify(x,locals={'b':b,'c':c,'W':W})) for x in ustr[i].split('|'))
    ok=True
    for (A1,A2) in ((X,Z),(Z,X)):
      for a1 in (1,-1):
        for a2 in (1,-1):
            if not ok: break
            o,nt=nn(sp.expand(sf+a1*A1*s1+a2*A2*s2)); mx=max(mx,nt); ok=ok and o
    res[(mode[i],ok)]+=1
    if ok: sp_pass.append(i)
print(time.time()-t0, mx); print(sorted(res.items()))
pickle.dump(sp_pass,open('sided_pass.pkl','wb'))
