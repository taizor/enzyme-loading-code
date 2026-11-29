"""Class (i), the 56 dead pairs (generators 20, 21, 24, 25): an all-T certificate in abstract chain symbols.
For a stop tier tau, the crude Bellman chain is A M - S' m (same-sign) or A q + (K + S')p (mixed, q = large part, p = small part; Lemma 119 chain with the stop
n_tau max(h(u)+u+, h(-u)+u-) <= n_tau((X_{tau-1}+[tau odd])q + (Z_{tau-1}+[tau even])p) by the mixed side bounds), and
beta_tau = (n+1)A + K + S', delta_tau = beta_tau - D (identity of Prop 159, Step 2), with
   K = n_tau c_tau M_tau >= 2 n0 (T >= 4),  D = beta_tau - delta_tau >= (n-1)K + 1,  S' >= 0,  A <= X - 1,  X >= 2 n0 + 2,  z >= n X + 2 n0.
P = lam t_f - lam chain - Q_tau(W) = k1 z + k0;  need k1 >= 0 and k1 (nX+2) + k0 >= 0 for all such values (coefficient test
after A = X-1-al, K = n0+ka, D = 1+d, X = 2n0+2+xi, n0 = 1+a0, n = 1+a; all new symbols >= 0)."""
import sys, sympy as sp
EXTRA = len(sys.argv)>1 and sys.argv[1]=="extra"
sys.argv=["x","4","1"]
from ksp_i_sym import upart, STARTS, n0, nL, z
al,ka,d,s,xi,a0,a=sp.symbols("al ka d s xi a0 a",nonnegative=True)
Xs=sp.Symbol("X"); Asym,K,D,S=sp.symbols("A K D S")
KPSTART=[si for si,v in enumerate(STARTS) if any(x!=0 for x in v[6:9])]
def nonneg(e,vs): 
    e=sp.expand(e); return e==0 or all(c>=0 for c in sp.Poly(e,*vs).coeffs())
sub={n0:1+a0,nL:1+a}
Xv=2*(1+a0)+2+xi
w_=sp.Symbol("w",nonnegative=True)
def orient_ok(Mx, mx, mixed):
    """Mx >= 0, mx <= 0 <= Mx + mx (mixed) or 0 <= mx <= Mx (same sign), coefficientwise on the domain"""
    zsub={z:(1+a)*Xv+2*(1+a0)+w_}
    def nn(e):
        e=sp.expand(sp.sympify(e).subs(zsub)); return e==0 or all(c>=0 for c in sp.Poly(e,a0,a,xi,w_).coeffs())
    return nn(Mx) and (nn(-mx) and nn(Mx+mx) if mixed else nn(mx) and nn(Mx-mx))
fails=[]; cnt=0; norient=0
for si in range(len(STARTS)):
    for gi in (20,21,24,25):
        tf,tU=upart(si,gi)
        if tU==(0,0): continue
        tf=sp.expand(tf.subs(sub)); tU=[sp.expand(x.subs(sub)) for x in tU]
        smp={a0:1,a:2,z:1000}
        i=0 if abs(tU[0].subs(smp))>=abs(tU[1].subs(smp)) else 1
        Mx,mx=tU[i],tU[1-i]
        sgnM=1 if Mx.subs(smp)>0 else -1; Mx,mx=sgnM*Mx,sgnM*mx      # w or -w: the Bellman chain is for h^D(-w), w >= 0
        mixed = mx.subs(smp)<0
        lam=1 if sp.degree(tf,z)==2 else z
        if sgnM<0: fails.append((si,gi,"negative orientation")); continue
        # the orientation and the order of the parts were read at a sample point: check them exactly on the domain
        # (n0 = 1+a0, n = 1+a, X = 2n0+2+xi, z = nX + 2n0 + w covers both parities)
        if not orient_ok(Mx, mx, mixed): fails.append((si,gi,"orientation not exact")); continue
        norient+=1
        chain = Asym*Mx + ((K+S)*(-mx) if mixed else -S*mx)    # mixed: Lemma 119 chain, stop n(X q + Z p + max side)
        if EXTRA:
            # Dead words ending in a C1 or FC entry at level 2 (referee D): C1 replaces the KP row by the image of the PU row,
            # FC by that of the KU row, so for a start whose PU (KU) row is zero a C1 (FC) letter also leaves a dead word.
            # On U ratios a C1 (FC) map is an X map plus the offset e1 (e2).  Carried to the cut L-1 this offset changes the
            # value by at most |t_U[idx]| * pr(tau+1, L-1) <= |t_U[idx]| * A/2, since the chain coefficient A >= n_tau X_{tau-1} pr(tau+1, L-1)
            # >= 2 pr(tau+1, L-1) (the stop coefficient is at least n_tau X_{tau-1} >= 2 and each later tier multiplies by n_t + 1).
            offs=[]
            if all(x==0 for x in STARTS[si][3:6]): offs.append(0)   # PU row zero: C1 stops possible
            if all(x==0 for x in STARTS[si][0:3]): offs.append(1)   # KU row zero: FC stops possible
            ext=0
            for idx in offs:
                cmpv=tU[idx]; sg=1 if cmpv.subs(smp)>=0 else -1
                ext=sp.Max(ext,0) if False else ext
                ext = ext + Asym*sg*cmpv/2     # sum over the available offsets (conservative)
            chain += ext
        beta=(2+a)*Asym+K+S
        P=sp.expand(lam*tf-lam*chain-(z**2-beta*(z+1)+beta-D))
        k1=P.coeff(z,1); k0=P.coeff(z,0); assert sp.expand(P-k1*z-k0)==0
        Kv=2*(1+a0)+ka
        rep={Asym:Xv-1-al,K:Kv,D:a*Kv+1+d,S:s,Xs:Xv}
        vs=[al,ka,d,s,xi,a0,a]
        cnt+=1; okk=False
        for Arep in (Xv-1-al, al):          # A <= X-1, or A >= 0 when A enters with nonneg sign
            rep[Asym]=Arep
            k1r=sp.expand(k1.subs(rep)); k0r=sp.expand(k0.subs(rep))
            if nonneg(k1r,vs) and nonneg(sp.expand(k1r*((1+a)*Xv+2*(1+a0))+k0r),vs): okk=True; break
        if not okk:
            fails.append((si,gi,sp.factor(k1r),sp.factor(k0r)))
print("abstract dead certificates"+(" with C1/FC stops" if EXTRA else "")+":",cnt,"pairs, failures:",len(fails))
print("sign pattern and order of the parts checked exactly on the domain:",norient,"pairs")
for f in fails[:10]: print(f)
