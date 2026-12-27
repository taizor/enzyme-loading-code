from core_threshold import threshold
import time, math
T=lambda u:('top',u)
known=[('Thm 5, n=2',[(2,'K','P')],1),('Thm 5, n=3',[(3,'K','P')],2),
 ('Thm 18 (1,1)',[(1,'K','P'),(1,T(0),'P')],2),('Thm 18 (1,2)',[(1,'K','P'),(2,T(0),'P')],5),('Thm 18 (2,1)',[(2,'K','P'),(1,T(0),'P')],(3+math.sqrt(33))/2),
 ('Thm 18 (2,2)',[(2,'K','P'),(2,T(0),'P')],7),
 ('Thm 19 (1,1,1)',[(1,'K','P'),(1,T(0),'P'),(1,T(1),'P')],4),
 ('Prop 11 siblings',[(1,'K','F'),(1,T(0),'P'),(1,T(0),'P')],1),('twins (1,2)',[(1,'K','P'),(2,'K','P')],2),('parallel',[(1,'K','P'),(1,'L','P')],0)]
for name,t,w in known:
    s=time.time(); v=threshold(t,hi=20); print(f'{name:18s} proved {w:7.3f}  found {v:7.3f}  {"ok" if abs(v-w)<0.02 else "DIFFERENT"}  {time.time()-s:.1f}s',flush=True)
