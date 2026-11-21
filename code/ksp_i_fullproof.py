"""Class (i), the full condition t_f >= h_{L-1}(-t_U) for the 328 (start, generator) pairs that do not need the dead support.
Bound function (valid for every start, since every Y0 lies in conv(H_0 u {(1-n0, n0+1), (n0+1, 1-n0)}), whose t = 0 values
obey the same bounds):  t = L - 1,
  mixed u (positive part p, negative part q):  p >= q: h(u) <= X p + Z q (t even), (X-1)p + (Z+1)q (t odd);
                                               p <  q: h(u) <= X q + Z p (t odd),  (X-1)q + (Z+1)p (t even);
  same-sign u = +(M, m) (M = max): h <= X M (t even), (X-1)M (t odd);  u = -(M, m): h <= X M (t odd), (X-1)M (t even).
Domain (Lemma 158(b) and Lemma 127):  T odd: z >= n X + 2 n0,  T even: z >= n(X + 1) + 2 n0;  X >= 2 n0 + 2, Z <= X - 1.
Substitution n0 = 1+a0, n = 1+a, X = 2n0+2+xi, Z = X-1-zeta, z = (lower bound) + w; coefficient test."""
import sys, itertools, sympy as sp
sys.argv=["x","4","1"]
from ksp_i_sym import upart, STARTS, GENS, NOKP, n0, nL, z
a0,a,xi,ze,w=sp.symbols("a0 a xi zeta w",nonnegative=True)
X,Z=sp.symbols("X Z")
PAIRS_DEAD={(12,24),(12,25),(15,20),(15,21),(16,24),(16,25),(17,20),(17,21),(19,20),(19,21),(20,24),(20,25)}
def sub_for(Teven):
    s={n0:1+a0,nL:1+a}; Xv=2*(1+a0)+2+xi; s2={X:Xv,Z:Xv-1-ze}
    zlow=(1+a)*(Xv+(1 if Teven else 0))+2*(1+a0)
    return s,s2,{z:zlow+w}
def sign_on(e,subs):
    e=sp.expand(e.subs(subs[0]).subs(subs[2]).subs(subs[1]))
    if e==0: return 0
    cs=sp.Poly(e,a0,a,xi,ze,w).coeffs()
    return 1 if all(c>=0 for c in cs) else (-1 if all(c<=0 for c in cs) else None)
def bound(u,Teven,subs):
    """upper bound of h_{L-1}(u) (t = L-1 has the parity of T)"""
    teven=Teven
    s=[sign_on(c,subs) for c in u]
    if None in s: return None
    if s[0]>=0 and s[1]>=0:                       # same-sign positive (or axis)
        sM=sign_on(u[0]-u[1],subs)
        if sM is None: return None
        Mx=u[0] if sM>=0 else u[1]
        return X*Mx if teven else (X-1)*Mx
    if s[0]<=0 and s[1]<=0:
        sM=sign_on(-u[0]+u[1],subs)
        if sM is None: return None
        Mx=-u[0] if sM>=0 else -u[1]
        return X*Mx if not teven else (X-1)*Mx
    p,q=(u[0],-u[1]) if s[0]>0 else (u[1],-u[0])
    spq=sign_on(p-q,subs)
    if spq is None: return None
    if spq>=0: return X*p+Z*q if teven else (X-1)*p+(Z+1)*q
    return X*q+Z*p if not teven else (X-1)*q+(Z+1)*p
fails=[]; cnt=0
for si in range(len(STARTS)):
    for gi in range(len(GENS)):
        if gi in (20,21,24,25): continue
        tf,tU=upart(si,gi)
        if tU==(0,0): continue
        for Teven in (True,False):
            subs=sub_for(Teven); cnt+=1
            u=(-tU[0],-tU[1]); b=bound(u,Teven,subs)
            if b is None: fails.append((si,gi,Teven,"sign")); continue
            if sign_on(tf-b,subs)!=1 and sp.expand((tf-b).subs(subs[0]).subs(subs[2]).subs(subs[1]))!=0:
                fails.append((si,gi,Teven,"value"))
print("checked",cnt,"cases; failures",len(fails))
from collections import Counter
print(Counter((f[3],f[2]) for f in fails)); print(fails[:30])
# ---- alive KP rows.  Box (proved in the text): every alive KP row at the cut L-1 has kp >= ||lead||_inf > 0.
# KP part of a generator (q_l, q_k): lead'.q_l + kp q_k >= ||lead||_inf (q_k - ||q_l||_1)  when q_k >= ||q_l||_1.
def absmax(vec,subs):
    best=None
    for c in vec:
        for sg in (1,-1):
            cand=sg*c
            if sign_on(cand,subs)!=1 and sp.expand(cand)!=0: continue
            if all(sign_on(cand-sg2*d,subs) in (0,1) for d in vec for sg2 in (1,-1)): best=cand
    return best
bad=[]; nchk=0
for gi in range(len(GENS)):
    g=GENS[gi]
    if all(x==0 for x in g[6:9]): continue
    for Teven in (True,False):
        subs=sub_for(Teven)
        ql=g[6:8]; qk=g[8]
        l1=sum(sp.Abs(x) for x in ql)
        l1=sum((x if sign_on(x,subs) in (0,1) else -x) for x in ql)
        if sign_on(qk-l1,subs) not in (0,1): bad.append(("qk<|ql|",gi,Teven))
for si in range(len(STARTS)):
    v=STARTS[si]
    states=[]
    if any(x!=0 for x in v[6:9]): states.append(("start",v[6:8]))
    if any(x!=0 for x in v[0:2]): states.append(("FC",v[0:2]))
    if any(x!=0 for x in v[3:5]): states.append(("C1",v[3:5]))
    for gi in (20,21,24,25):
        g=GENS[gi]; tf,tU=upart(si,gi)
        for Teven in (True,False):
            subs=sub_for(Teven)
            u=(-tU[0],-tU[1]); b=bound(u,Teven,subs) if tU!=(0,0) else 0
            if b is None: bad.append(("sign",si,gi,Teven)); continue
            l1=sum((x if sign_on(x,subs) in (0,1) else -x) for x in g[6:8])
            for name,lead in states:
                nchk+=1
                A_=absmax(lead,subs)
                if A_ is None: bad.append(("lead",si,gi,name)); continue
                tot=tf-b+A_*(g[8]-l1)
                if sign_on(tot,subs) not in (0,1): bad.append(("coupled",si,gi,Teven,name))
print("alive coupled checks:",nchk,"failures:",bad[:20],len(bad))

# pairs with t_U = 0: need t_f >= 0
z0=[]
for si in range(len(STARTS)):
    for gi in range(len(GENS)):
        tf,tU=upart(si,gi)
        if tU==(0,0) and tf!=0:
            for Teven in (True,False):
                if sign_on(tf,sub_for(Teven)) not in (0,1): z0.append((si,gi))
print("pairs with t_U = 0 and t_f not >= 0:",z0)
