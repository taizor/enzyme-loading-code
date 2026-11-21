"""One-tier open problems of Proposition 73 (as in ksp_cert.py): every last letter's entry level-0 -> final is positive
for n >= 1 and W >= 2n - 1 (n = 1 + a, W = 2n - 1 + s: all coefficients > 0)."""
import sys, sympy as sp
sys.argv=["x","4","1"]
import ksp_mitm as M
W,n=sp.symbols("W n"); a_,s_=sp.symbols("a s")
bad=0;cnt=0
for Lt,_ in M.LET["last"]:
    e=Lt.get((M.Z[0],M.TL.FINAL))
    if e is None: continue
    cnt+=1; p=sp.Poly(sp.expand(sp.sympify(e).subs(W,2*n-1+s_).subs(n,1+a_)),a_,s_)
    if not all(c>0 for c in p.coeffs()): bad+=1
print("last letters with a level-0 -> final entry:",cnt,"not positive:",bad)
