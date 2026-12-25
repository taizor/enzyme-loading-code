# exploration only (floating point or sampling); never a premise of a Lean proof
exec(open('exploration/phase42/cond5.py').read().split("names=")[0])
A=[1,1.2,1.5,2]
K={a:(9,) for a in A}; BL={}; dirc={}; g0=(9,)
for ns in S:
    f,_=forms(ns); L=len(ns)-1; cc=ns[L]; c,d=cd(ns); X=Xs(ns)
    for j in range(1,L-2):
        Xj,Zj=XZ(ns,j); M=pr(ns,j+1,L); u=(ns[1]+1)*ns[0]+1; R2=(Xj-1)*(Zj+2)
        V=max(f[0],f['F'])-1-Xj
        for a in A: K[a]=min(K[a],((2-a/u)*V/((cc+1)*M*Xj),ns,j))
        g0=min(g0,((f['F']-cc*(X[L-1]+eps(L-1)))*V/(cc*M*R2),ns,j))
        for t in range(L):
            b=B(ns,c,t,L-1)
            cat='one' if (t==1 and ns[1]==1) else ('even' if t%2==0 else 'odd1' if ns[t]==1 else 'odd2') if t<=j else ('j+1e' if j%2==0 else 'j+1o') if t==j+1 else '>'
            VV=f[1]-1-Xj if cat=='one' else V
            r=(b*VV/((cc+1)*M*R2),ns,j,t); dirc[cat]=min(dirc.get(cat,(9,)),r)
            for a in A:
                q=(b*u*Xj/((2*u-a)*R2),ns,j,t); BL[(cat,a)]=min(BL.get((cat,a),(9,)),q)
print(K); print('F',g0)
for k in dirc: print(k,'direct',dirc[k]); 
for k in BL: print(k,BL[k])
