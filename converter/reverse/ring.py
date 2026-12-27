import core_threshold as c, functools
orig=c.feasible
def thr(t,box,tol=2e-5,hi=12.):
    lo=.01
    while hi-lo>tol:
        m=(lo+hi)/2
        if orig(t,m,B=box): lo=m
        else: hi=m
    return (lo+hi)/2
def ring(*n):
    e='ABCDEFGH'[:len(n)]; return [(n[i],e[i],e[(i+1)%len(n)]) for i in range(len(n))]
if __name__=='__main__':
  for n,b in [((1,1,1),6),((1,1,1),20),((2,2,2),12),((2,2,2),30),((1,1,2),10),((1,2,2),12),((1,1,3),15),((3,3,3),20),((1,1,1,1),6),((1,2,1,2),12),((1,1,1,1,1),6)]:
    try: print(n,'box',b,'omega =',round(thr(ring(*n),b)+1,5),flush=True)
    except Exception as x: print(n,b,x,flush=True)
