"""Second form of the ring conjecture (after two misses of the first one), again fixed before the new networks were computed.
omega = largest root, over all sets S of tiers with |S| = N mod 2 (S: tiers whose two enzymes have the same sign), S not everything, of
  prod_{i not in S} (omega - n_i)/n_i * prod_{i in S} (omega + n_i)/(n_i + 1) = 1."""
from itertools import combinations
from math import prod
from core_threshold import feasible
from ring import ring
def omega_ring2(n):
    N=len(n); best=(0,None)
    for k in range(N%2,N,2):
        for S in combinations(range(N),k):
            f=lambda w: prod((w+n[i])/(n[i]+1) if i in S else (w-n[i])/n[i] for i in range(N))-1
            lo=max(n[i] for i in range(N) if i not in S); hi=99.
            for _ in range(200):
                m=(lo+hi)/2
                if f(m)<0: lo=m
                else: hi=m
            best=max(best,(lo,S))
    return best
if __name__=='__main__':
    d=5e-3
    print('old data',{n:round(omega_ring2(n)[0],4) for n in [(1,1,1),(1,1,2),(1,2,2),(1,1,3),(2,2,2),(3,3,3),(1,2,3),(2,2,3),(2,3,3),(1,3,3),(1,1,2,2),(1,2,2,2),(1,2,1,2),(1,1,1,1),(1,1,1,1,1),(1,1,1,1,2)]})
    for tag,L in [('refit',[(1,1,1,3),(2,1,3,1)]),('new',[(1,1,2,3),(1,1,1,2),(1,1,1,4),(1,3,1,3),(1,2,2,3),(1,1,3,3),(2,1,2,3)])]:
        for n in L:
            p,S=omega_ring2(n)
            try: a=feasible(ring(*n),p-1-d,B=4*max(n)+4); b=feasible(ring(*n),p-1+d,B=4*max(n)+4); print(tag,n,f'omega {p:.4f} S={S}','ok' if a and not b else f'MISS {a} {b}',flush=True)
            except Exception as e: print(tag,n,f'omega {p:.4f} not decided',flush=True)
