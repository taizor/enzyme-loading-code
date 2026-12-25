# exploration only (floating point or sampling); never a premise of a Lean proof
exec(open('exploration/phase42/cond5.py').read().split("names=")[0])
w=[(9,)]*4
for ns in S:
    f,_=forms(ns); L=len(ns)-1; cc=ns[L]; c,d=cd(ns); X=Xs(ns)
    for j in range(1,L-2):
        Xj,Zj=XZ(ns,j); M=pr(ns,j+1,L)
        for t in range(j):
            A=max(chain(ns,X,t,j)); b=B(ns,c,t,L-1)
            V=max(f[0],f['F'],f[t])-1-Xj; Va=max(f[0],f['F'])-1-Xj
            E1=A*min(Xj,Xj+Zj-A)+Xj; E2=A*min(A,Xj+Zj-A)+Xj
            w[0]=min(w[0],(b*V/((cc+1)*M*E1),ns,j,t)); w[1]=min(w[1],(b*V/((cc+1)*M*E2),ns,j,t))
            w[2]=min(w[2],(Xj*(Zj+1)/E1,ns,j,t)); w[3]=min(w[3],(Xj*(Zj+1)/E2,ns,j,t))
print(*w,sep='\n')
