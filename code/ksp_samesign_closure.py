"""Numerical closure test of the envelope families of the same-sign automaton (ksp_samesign.py) and the single dominators
(K<-S^(j) <= beta, K<-start-small <= beta, k<-B^(j) <= S^(1)) at 20,000 random sizes.  Usage: ksp_samesign_closure.py"""
import random, numpy as np
def paths(ns):
    """values (alpha,gamma) of the named path families at the last tier t = len(ns)-1"""
    t=len(ns)-1
    def step(v,side,op,tt):
        a,g=v; n=ns[tt]; ev=tt%2==0
        if op=="F": return ((n+1)*a,(n+1)*g+n) if ev else ((n+1)*a+n,(n+1)*g)
        if op=="f": return ((n+1)*a+n,(n+1)*g) if ev else ((n+1)*a,(n+1)*g+n)
        if op=="k": return (n*a,n*g+n) if ev else (n*a+n+1,n*g)
        if op=="K": return (n*a+n+1,n*g) if ev else (n*a,n*g+n)
    def run(start,ops):
        v=start
        for tt,op in enumerate(ops,1): v=step(v,None,op,tt)
        return v
    n0=ns[0]; b0=(n0+1,n0); s0=(n0,n0)
    P={}
    P["b"]=run(b0,"F"*t)
    for j in range(2,t+1): P[f"B{j}"]=run(b0,"k"+"f"*(j-2)+"K"+"F"*(t-j))
    for j in range(1,t+1): P[f"S{j}"]=run(b0,"F"*(j-1)+"k"+"f"*(t-j))
    P["s"]=run(s0,"f"*t)
    # excluded: K at t from S^(j) j>=2 or s ; k at t from B^(j)
    X={}
    for j in range(2,t): X[f"K<-S{j}"]=run(b0,"F"*(j-1)+"k"+"f"*(t-1-j)+"K")
    X["K<-s"]=run(s0,"f"*(t-1)+"K") if t>=1 else None
    for j in range(2,t): X[f"k<-B{j}"]=run(b0,"k"+"f"*(j-2)+"K"+"F"*(t-1-j)+"k")
    return P,X
random.seed(3); S=np.linspace(0,1,401); viol={}
for _ in range(20000):
    t=random.randint(2,9); ns=[random.choice([1,1,2,3,5,9,30]) for _ in range(t+1)]
    P,X=paths(ns)
    big=[P["b"]]+[P[k] for k in P if k.startswith("B")]; small=[P[k] for k in P if k.startswith("S")]+[P["s"]]
    vb=np.max([[a-g*s for s in S] for a,g in big],0); vs=np.max([[a-g*s for s in S] for a,g in small],0)
    for k,(a,g) in X.items():
        v=a-g*S; ref=vb if k.startswith("K") else vs
        if (v>ref*(1+1e-12)+1e-9).any(): viol[k.split("<")[0]+"<-"+k.split("-")[1][0]]=viol.get(k.split("<")[0]+"<-"+k.split("-")[1][0],0)+1
print("violations of envelope closure (excluded transition above the included envelope):", viol)
cand={"K<-S":["b","B_t","b|B_t"],"K<-s":["b","B_t","b|B_t"],"k<-B":["S1","S_t","S1|S_t","s"]}
cnt={}
random.seed(5)
for _ in range(20000):
    t=random.randint(3,9); ns=[random.choice([1,1,2,3,5,9,30]) for _ in range(t+1)]
    P,X=paths(ns)
    def val(name):
        if name=="B_t": return np.array([P[f"B{t}"][0]-P[f"B{t}"][1]*s for s in S])
        if name=="S_t": return np.array([P[f"S{t}"][0]-P[f"S{t}"][1]*s for s in S])
        if "|" in name: return np.maximum(*[val(x) for x in name.split("|")])
        return np.array([P[name][0]-P[name][1]*s for s in S])
    for k,(a,g) in X.items():
        typ=k.split("<-")[0]+"<-"+k.split("<-")[1][0]
        v=a-g*S
        for c in cand[typ]:
            ok=not (v>val(c)*(1+1e-12)+1e-9).any()
            cnt[(typ,c)]=cnt.get((typ,c),0)+(0 if ok else 1)
print("failures of single dominators:", cnt)
