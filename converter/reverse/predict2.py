"""Two checks per network: feasible just below the predicted threshold, infeasible just above it."""
from core_threshold import feasible
from ring import ring
from predict import omega_ring, omega_same
d=5e-3
L=[('same',n) for n in [(1,3,3),(2,3,4),(1,1,1,2),(1,2,2,3),(2,2,2,2)]]+[('ring',n) for n in [(1,1,1,3),(2,1,3,1),(1,1,1,1,2),(1,1,2,1,2),(1,1,1,1,1,1)]]
for k,n in L:
    p=(omega_ring if k=='ring' else omega_same)(n); t=ring(*n) if k=='ring' else [(a,'K','P') for a in n]
    try: a=feasible(t,p-1-d,B=4*max(n)+4); b=feasible(t,p-1+d,B=4*max(n)+4); print(k,n,f'omega {p:.4f}','ok' if a and not b else f'MISS {a} {b}',flush=True)
    except Exception as e: print(k,n,'not decided',e,flush=True)
