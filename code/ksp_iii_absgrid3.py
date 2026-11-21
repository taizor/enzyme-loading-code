"""Prefix exact (real chain up to tier j), suffix abstract (M >= 2 free, S in [0, M-1], parity free),
or M = 1 (j = L-1, parity tied). Excludes T <= 4, i.e. L <= 3 (L = T-1)."""
import itertools
rows=lambda c,W:[(W+1,c,c+1),(W+c+1,0,c+1),(W-c+1,c,1),(W-c+1,0,c),(W+1,c+1,c),(W+c+1,1,c),(W+1,c,c),(W+c+1,1,c)]
V=(1,2,3,5,10,30,100)
worst=(9,)
for jlen in range(2,5):            # tiers 0..j, j = jlen-1 >= 1
 for ns in itertools.product(V,repeat=jlen):
  X=ns[0]+1;Z=ns[0]
  for s in range(1,jlen):
   n=ns[s]
   if s%2: Xp,Zp=X,Z; X,Z=(n+1)*X+n,(n+1)*Z
   else: Xp,Zp=X,Z; X,Z=(n+1)*X,(n+1)*Z+n
  j=jlen-1; nj=ns[-1]; Xj,Zj=X,Z; Xh=(nj+1)*Xp+nj
  for c in (1,2,3,10,100):
   for M in (1,2,3,4,6,11,31,101,1000):
    if M==1 and j+1<=3: continue          # L = j+1 <= 3 means T <= 4
    for Sf in (0,0.25,0.5,0.75,1):
     S=round(Sf*(M-1)); Xt=Xj*M+S; Zt=Zj*M+(M-1-S); Pi=(Xt+Zt+1)/2
     for par in (0,1):
      if M==1 and par!=(j%2): continue
      b0=(c+1)*Xt+Pi+Zt if par else (c+1)*(Pi+Zt)+Xt
      W=max(b0-2,c*(Xt+2*Zt+1)+1)
      if Xh>=W+1: worst=min(worst,(-9,ns,c,M,S,par)); continue
      sig=Xh*(W+1)/(W+1-Xh); eps=Xh/(W+1-Xh)
      for gt,gp,gk in rows(c,W):
       v=(gt-eps*gp-gk*((sig+1)*M-1))/gt
       if v<worst[0]: worst=(round(v,4),ns,c,M,S,par)
print("worst:",worst)
