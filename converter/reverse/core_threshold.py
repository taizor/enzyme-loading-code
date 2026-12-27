"""Reverse direction: thresholds from the core conditions alone (numerical, NOT a proof).

A network is a list of tiers (n, kinase, phosphatase); an enzyme is a string (external) or ('top', u).
For fixed W we ask whether some z != 0 satisfies the closed versions of
  Kin: every step is at most the spread of its two enzymes,
  (M), (E), (S): every law has a reason, reasons without circles.
W* is the largest W for which this mixed-integer linear program is feasible (bisection).
"""
import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

class LP:
    def __init__(s): s.lb=[]; s.ub=[]; s.int=[]; s.rows=[]
    def var(s, lo, hi, integer=0): s.lb.append(lo); s.ub.append(hi); s.int.append(integer); return len(s.lb)-1
    def le(s, coef, rhs): s.rows.append((coef, rhs))          # sum coef <= rhs
    def feasible(s):
        A=np.zeros((len(s.rows),len(s.lb))); b=np.zeros(len(s.rows))
        for i,(c,r) in enumerate(s.rows):
            for j,v in c: A[i,j]+=v
            b[i]=r
        r=milp(np.zeros(len(s.lb)),constraints=LinearConstraint(A,-np.inf,b),bounds=Bounds(s.lb,s.ub),integrality=np.array(s.int),options={'time_limit':200})
        if r.status==0: return True
        if r.status==2: return False
        raise RuntimeError(r.message)

def feasible(tiers, W, B=None):
    w=W+1; ext=sorted({e for _,k,p in tiers for e in (k,p) if isinstance(e,str)})
    B=B or 4.0*max(1,W)            # box for z after the normalization max |z_enzyme| = 1 at one enzyme
    laws=[('e',e) for e in ext]+[('t',t) for t in range(len(tiers))]
    enz=[('e',e) for e in ext]+sorted({('top',e[1]) for _,k,p in tiers for e in (k,p) if not isinstance(e,str)})
    for norm in enz:               # z(norm) = 1 and all other enzymes in [-1, 1]
        L=LP(); z={}
        for e in ext: z['e',e]=L.var(-1,1)
        for t,(n,_,_) in enumerate(tiers):
            for k in range(n+1): z[t,k]=L.var(-B,B)
        ze=lambda e: z['e',e] if isinstance(e,str) else z[e[1],tiers[e[1]][0]]
        for e in enz:
            v=z[e] if e[0]=='e' else z[e[1],tiers[e[1]][0]]
            L.le([(v,1)],1); L.le([(v,-1)],1)
            if e==norm: L.le([(v,-1)],-1)
        for t,(n,k,p) in enumerate(tiers):
            a,b=ze(k),ze(p); s=L.var(0,1,1)      # which enzyme is larger; one sign for the tier
            M=6*B
            for i in range(n):
                for sg in (1,-1):
                    d=[(z[t,i+1],sg),(z[t,i],-sg)]
                    L.le(d+[(a,-1),(b,1),(s,-M)],0); L.le(d+[(a,1),(b,-1),(s,M)],M)
        order={l:L.var(0,len(laws)) for l in laws}
        lw=lambda e: ('e',e) if isinstance(e,str) else ('t',e[1])
        M=4*w*B
        def imp(r,coef,rhs): L.le(coef+[(r,M)],rhs+M)
        reasons={l:[] for l in laws}
        for t,(n,k,p) in enumerate(tiers):
            for i in range(n+1):
                for j in range(n+1):
                    if i!=j:
                        r=L.var(0,1,1); reasons['t',t].append(r); imp(r,[(z[t,i],1)],0); imp(r,[(z[t,j],-1)],0)
            for e in (k,p):
                v=ze(e); le=lw(e)
                if le==('t',t): continue
                for i in range(n+1):
                    for sg in (1,-1):
                        r=L.var(0,1,1); reasons['t',t].append(r)      # (E): -z_e <= z_i <= 0 <= z_e
                        imp(r,[(v,-sg)],0); imp(r,[(z[t,i],sg)],0); imp(r,[(z[t,i],-sg),(v,-sg)],0)
                        L.le([(order[le],1),(order['t',t],-1),(r,2*len(laws))],2*len(laws)-1)
                        r=L.var(0,1,1); reasons[le].append(r)         # (S): z_e >= 0, z_i <= -w z_e
                        imp(r,[(v,-sg)],0); imp(r,[(z[t,i],sg),(v,sg*w)],0)
                        L.le([(order['t',t],1),(order[le],-1),(r,2*len(laws))],2*len(laws)-1)
        for l in laws: L.le([(r,-1) for r in reasons[l]],-1)
        if L.feasible(): return True
    return False

def threshold(tiers, hi=40.0, tol=2e-3):
    lo=0.01
    if not feasible(tiers,lo): return 0.0
    while hi-lo>tol:
        m=(lo+hi)/2
        if feasible(tiers,m): lo=m
        else: hi=m
    return (lo+hi)/2
