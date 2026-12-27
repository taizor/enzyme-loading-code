"""Conjectured closed forms, fixed BEFORE the networks below were computed."""
from math import prod
from ring import thr, ring
def root(f,lo,hi=60.):
    for _ in range(200):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    return lo
def omega_ring(n):
    N=len(n); top=max(n)
    if N%2==0: return root(lambda w: prod(w-a for a in n)-prod(n), top)
    return max(root(lambda w: prod(w-a for i,a in enumerate(n) if i!=j)*(w+n[j])-prod(a for i,a in enumerate(n) if i!=j)*(n[j]+1), max(a for i,a in enumerate(n) if i!=j)) for j in range(N))
def omega_same(n): s=sorted(n); return s[-1]+s[-2]
if __name__=='__main__':
    for n in [(1,2,3),(3,1,2),(2,2,3),(2,3,3),(1,3,3),(1,1,2,2),(1,2,2,2),(1,1,1,3),(2,1,3,1),(1,1,1,1,2),(1,1,2,1,2),(1,1,1,1,1,1)]:
        p=omega_ring(n)
        try: v=thr(ring(*n),4*max(n)+4,tol=2e-4); print('ring',n,f'predicted {p:.4f} computed {v+1:.4f}','ok' if abs(p-v-1)<2e-3 else 'MISS',flush=True)
        except Exception as e: print('ring',n,f'predicted {p:.4f}','not decided',e,flush=True)
    for n in [(1,3,3),(2,3,4),(1,1,1,2),(1,2,2,3),(2,2,2,2)]:
        v=thr([(a,'K','P') for a in n],4*max(n)+4,tol=2e-4); p=omega_same(n); print('same',n,f'predicted {p:.4f} computed {v+1:.4f}','ok' if abs(p-v-1)<2e-3 else 'MISS',flush=True)
