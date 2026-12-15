# Phase 09 (B6): exploration of the 4-variable relaxation of the K row test (all 1,178 rows pass); the Lean check is EL.KPCov.kpOK.
# Usage: python3 -I converter/kp_relax_search.py  (reads review/certificates/s88_cert.json.gz of v2.31; path inside)
import json,gzip,sympy as sp, time, sys
s=json.load(gzip.open('/tmp/v231/x/enzyme-loading-code-v2.31/review/certificates/s88_cert.json.gz'))
b,c,W=sp.symbols('b c W'); B,C,M,Dp=sp.symbols('B C M Dp')
syms={'b':b,'c':c,'W':W}
mu=7+M; bb=1+B; cc=1+C
D=((mu+1)*(bb*cc+2*bb-2)+2*bb*cc+Dp)/2
Wsub=mu+D
def P(e): return sp.expand(e.subs({b:bb,c:cc,W:Wsub},simultaneous=True))
def nn(e): 
    p=sp.Poly(e,B,C,M,Dp); return all(co>=0 for co in p.coeffs()), len(p.terms())
bad=[];t0=time.time();mx=0
for key in s["kp"]:
    sc,k1,k2=(P(sp.sympify(x,locals=syms)) for x in key.split('|'))
    ok,_=nn(k1)
    if not ok: bad.append(('k1',key)); continue
    for s1 in (1,-1):
        for s2 in (1,-1):
            ok,nt=nn(sp.expand(k1*D+s1*k2*mu+s2*sc)); mx=max(mx,nt)
            if not ok: bad.append(('E',s1,s2,key))
print(len(bad), time.time()-t0, mx); print(bad[:4])
