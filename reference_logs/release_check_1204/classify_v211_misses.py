"""exact coefficient tests of two damaged statements of P145_c2 (region gen) on all 12,096 K rows: theta sign reversed
(hd A - hn B) and the box constant of |c| x 100; a failing case is an exact violation of the coefficient test (not a
counterexample to the statement), a pass for all rows shows that the damaged statement holds (class A)"""
import sys,pickle,json,time; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'review', 'lib'))
from multiprocessing import Pool
import core_d as K, c23t
Kr,Pr,Ul,reps,partner=pickle.load(open('/tmp/w/v29/top.pkl','rb'))
T=None
def init():
    global T; T=c23t.TesterTop('gen')
def work(i0):
    C=K.ctx9(); out=[]; T.cache.clear()
    for i in range(i0,min(i0+48,len(Kr))):
        r=tuple(C.from_dict({tuple(k):v for k,v in x}) for x in Kr[i])
        Z,hn,hd=T.Z,T.D['hn'],T.D['hd']
        parts=[T.split(r[1]),T.split(r[0]),T.split(r[2])]
        for si,sim in enumerate(T.D['sims']):
            Lp,Lm=[],[]
            for P_,cf in zip(parts,T.D['coef']):
                Tt={}
                for (g,t,rr),p in P_.items():
                    Tt[t]=Tt.get(t,Z)+(p if g==0 else sim[g-1]*p)
                Lp.append(cf*(hd*Tt.get(0,Z)+hn*Tt.get(1,Z))); Lm.append(cf*(hd*Tt.get(0,Z)-hn*Tt.get(1,Z)))
            for s1 in (1,-1):
                for s2 in (1,-1):
                    if not T.pos(Lm[0]-s1*Lm[1]-s2*Lm[2]): out.append(('theta_sign',i,si,s1,s2))
                    if not T.pos(Lp[0]-100*s1*Lp[1]-s2*Lp[2]): out.append(('c_x100',i,si,s1,s2))
    return out
def work2(i0): return i0,work(i0)
if __name__=='__main__':
    import os
    t=time.time(); part='damA_part.json'
    done=json.load(open(part)) if os.path.exists(part) else {}
    todo=[i for i in range(0,len(Kr),48) if str(i) not in done]
    with Pool(2,initializer=init) as p:
        for k,(i0,b) in enumerate(p.imap_unordered(work2,todo)):
            done[str(i0)]=b; json.dump(done,open(part,'w'))
            if k%10==0: print(len(done),'/',len(range(0,len(Kr),48)),sum(len(v) for v in done.values()),f'{time.time()-t:.0f}s',flush=True)
    bad=[x for v in done.values() for x in v]
    json.dump(bad,open('damA.json','w')); print('done',len(bad),{x:sum(1 for b in bad if b[0]==x) for x in ('theta_sign','c_x100')},f'{time.time()-t:.0f}s')
