from core_threshold import threshold
import time
T=lambda u:('top',u)
def same(*ns): return [(n,'K','P') for n in ns]
nets=[('same pair (1,1,1)',same(1,1,1)),('same pair (1,1,2)',same(1,1,2)),('same pair (1,2,2)',same(1,2,2)),('same pair (1,2,3)',same(1,2,3)),('same pair (2,2,2)',same(2,2,2)),('same pair (1,1,1,1)',same(1,1,1,1)),
 ('3 siblings 1;1,1,1',[(1,'K','F'),(1,T(0),'P'),(1,T(0),'P'),(1,T(0),'P')]),('3 siblings 1;1,2,2',[(1,'K','F'),(1,T(0),'P'),(2,T(0),'P'),(2,T(0),'P')]),
 ('mutual activation, one P',[(1,T(1),'P'),(1,T(0),'P')]),('mutual activation, two P',[(1,T(1),'P'),(1,T(0),'F')]),
 ('top acts as phosphatase',[(1,'K','P'),(1,'L',T(0))]),('same, L=K',[(1,'K','P'),(1,'K',T(0))]),('same, L=P',[(1,'K','P'),(1,'P',T(0))]),('feed-forward K',[(1,'K','P'),(2,'K',T(0))]),
 ('kinase ring K-P,P-Q,Q-K',[(1,'K','P'),(1,'P','Q'),(1,'Q','K')]),('ring sizes 2,2,2',[(2,'K','P'),(2,'P','Q'),(2,'Q','K')]),('ring sizes 1,1,2',[(1,'K','P'),(1,'P','Q'),(2,'Q','K')]),('ring of 4',[(1,'K','P'),(1,'P','Q'),(1,'Q','R'),(1,'R','K')])]
for name,t in nets:
    s=time.time()
    try: print(f'{name:28s} W* ~ {threshold(t,hi=40,tol=4e-3):7.3f}  {time.time()-s:.0f}s',flush=True)
    except Exception as e: print(name,'not decided:',e,flush=True)
