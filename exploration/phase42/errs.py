# exploration only (floating point or sampling); never a premise of a Lean proof
exec(open('exploration/phase42/p5lib.py').read())
import itertools
def eps(t): return 1 if t%2==0 else 0
def Xs(ns): return [XZ(ns,t)[0] for t in range(len(ns)-1)]
def sc(ns,X,t): return ns[0] if t==0 else ns[t]*(X[t-1]+eps(t-1))
def chain(ns,X,tau,t):
    a=b=sc(ns,X,tau)
    for s in range(tau+1,t+1): a,b=(ns[s]+1)*b+ns[s],(ns[s]+1)*a
    return a,b   # -y<=a, y<=b
UKU=[E for E in M12 if lev(E,(1,2,3),(10,11,12))]
def excess(ns,j,W):
    """per letter: kp in terms of Y=-kp: want -Y<=A kt+E, Y<=B kt+E. returns worst E for: stop, chain, global"""
    X=Xs(ns); n=ns[j]; hi=X[j-1]-1+eps(j-1); lo=-(X[j-1]-eps(j-1))
    pts=[(a,b) for a in(lo,hi) for b in(lo,hi)]
    ghi=X[j]-1+eps(j); glo=X[j]-eps(j); s=sc(ns,X,j)
    wS=wC=wG=0; pmax=0; ks=1e18
    for E in UKU:
        A=mat(E,n,W)[1:4,10:13]
        v=np.array([[1,a,b] for a,b in pts])@A
        ks=min(ks,v[:,0].min())
        pmax=max(pmax,(np.abs(v[:,1])).max())
        G=max((v[:,2]-glo*v[:,0]).max(),(-v[:,2]-ghi*v[:,0]).max()); wG=max(wG,G)
        S=max((np.abs(v[:,2])-s*v[:,0]).max(),0)
        C=0
        for tau in range(j):
            a,b=chain(ns,X,tau,j-1); a2,b2=chain(ns,X,tau,j)
            L_,H_=max(lo,-a),min(hi,b)
            v=np.array([[1,p,q] for p in(L_,H_) for q in(L_,H_)])@A
            C=max(C,(v[:,2]-a2*v[:,0]).max(),(-v[:,2]-b2*v[:,0]).max())
        alive=lev(E,(7,8,9),(16,17,18)) or lev(E,(1,2,3),(16,17,18))
        if S<=C: wS=max(wS,S)
        else: wC=max(wC,C)
        if S>0.3*W and not alive: print('nonstop, no KP',A)
    return wG,wS,wC,pmax,ks,X
if __name__=='__main__':
    for ns in [[1]*5,[1]*6,[1]*7,[1]*8,[1,1,1,1,100],[2,3,5,7,11,13,17],[30]*5,[30]*6,[1000,1,1,1,1],[1,1000,1,1,1],[1,1,1000,1,1],[1,1,1,1000,1]]:
        W=wstar(ns); L=len(ns)-1
        for j in range(1,L-2):
            g,s,c,p,k,X=excess(ns,j,W); M=np.prod([x+1. for x in ns[j+1:L]]); cc=ns[L]
            Et=(max(g,s,c)+p)*M/k
            # final needs: (c+1)(A_tau+Et)<=~ z ; report slack
            sl=1e18
            for tau in range(L):
                a,b=chain(ns,X+[0],tau,L-1); sl=min(sl,(W+1)/(cc+1)-max(a,b))
            sg=(W+1)/cc-X[L-1] if L-1<len(X) else None
            print(ns,'j',j,'W',round(W,1),'E glob/stop/chain',round(g,1),round(s,1),round(c,1),'pt',round(p,1),'kt>=',round(k,1),'| X_j',X[j],'E/X_j^2',round(max(g,s,c)/X[j]**2,3),'| Et',round(Et,3),'chain slack',round(sl,3),'glob slack',round(sg,3))
