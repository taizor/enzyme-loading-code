"""Lemmas 6 and 7: det G = sum_S D(S) prod_{i in S} U_i[1] prod_{i not in S} U_i[0] on random matrices.
G is a block-diagonal upstream matrix (k parts, law row l_i and input column y_i in part i) coupled to a downstream
block D_0 only through the law rows (entries w_i) and the input columns (entries v_i).  U_i[0] = P_0 and U_i[1] = P_1
are the coefficients of the part's determinant as an affine function of its entry (l_i, y_i); D(S) is the bordered
downstream determinant with the inputs in S conserved.  Usage: compose_identity_check.py"""
import numpy as np, itertools
rng=np.random.default_rng(1)
def check(k, sizes, m):
    A_blocks=[rng.normal(size=(s,s)) for s in sizes]
    N=sum(sizes); A=np.zeros((N,N)); off=0; ell=[]; ys=[]
    for B,s in zip(A_blocks,sizes):
        A[off:off+s,off:off+s]=B; l=off+rng.integers(s); y=off+rng.integers(s); ell.append(l); ys.append(y); off+=s
    D0=rng.normal(size=(m,m)); V=rng.normal(size=(m,k)); Wm=rng.normal(size=(m,k))
    G=np.zeros((N+m,N+m)); G[:N,:N]=A; G[N:,N:]=D0
    for i in range(k):
        G[ell[i],N:]=Wm[:,i]; G[N:,ys[i]]=V[:,i]
    a=[A[ell[i],ys[i]] for i in range(k)]
    def P(i,t):
        B=A.copy(); B[ell[i],ys[i]]=t; o=sum(sizes[:i]); s=sizes[i]; return np.linalg.det(B[o:o+s,o:o+s])
    U0=[P(i,0) for i in range(k)]; U1=[P(i,1)-P(i,0) for i in range(k)]
    tot=0
    for T in itertools.chain.from_iterable(itertools.combinations(range(k),r) for r in range(k+1)):
        T=list(T); q=len(T); M=np.zeros((q+m,q+m)); M[q:,q:]=D0
        for j,i in enumerate(T): M[j,j]=a[i]; M[j,q:]=Wm[:,i]; M[q:,j]=V[:,i]
        DT=np.linalg.det(M); tot+=DT*np.prod([U1[i] for i in T])*np.prod([U0[i] for i in range(k) if i not in T])
    return np.linalg.det(G), tot
worst=0.0; cases=0
for k,sizes,m in [(1,[3],4),(2,[3,2],5),(3,[2,3,2],4),(3,[1,2,3],6)]*25:
    g,t=check(k,sizes,m); worst=max(worst,abs(g-t)/abs(g)); cases+=1
print(f"{cases} random cases with k = 1, 2, 3 inputs: largest relative error {worst:.1e}", "PASS" if worst < 1e-9 else "FAIL")
