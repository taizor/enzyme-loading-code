"""Directions of the level-1 rows (s_U, s_K, s_P) of two-tier tails (Nov 12). Usage: python3 ksp_taildir.py"""
import sys, numpy as np, collections, pickle
sys.path.insert(0,'.')
import ksp_tails as KT
def dirs(b,c,Wv):
    out=collections.Counter(); angs={'U':collections.Counter(),'K':collections.Counter(),'P':collections.Counter()}
    fin=KT.IDX[KT.TL.FINAL]
    M2=[M[:,fin] for M in KT.mats('last',c,Wv)]
    for M1 in KT.mats('mid',b,Wv):
        for r in M2:
            s=(M1@r)[KT.I1]
            if np.abs(s).max()==0: continue
            for nm,sl in (('U',s[1:3]),('K',s[4:6]),('P',s[7:9])):
                if np.abs(sl).max()<1e-9*np.abs(s).max(): angs[nm]['zero']+=1
                else:
                    d=sl/np.abs(sl).max(); angs[nm][tuple(np.round(d,4))]+=1
    return angs
for b,c,Wv in ((2,3,80.0),(3,1,50.0)):
    a=dirs(b,c,Wv)
    for nm in 'UKP':
        print(b,c,Wv,nm,len(a[nm]),'distinct directions; top:',a[nm].most_common(14))
print('---')
for b,c,Wv in ((2,3,80.0),(3,1,50.0),(1,1,30.0),(4,4,400.0)):
    fin=KT.IDX[KT.TL.FINAL]; M2=[M[:,fin] for M in KT.mats('last',c,Wv)]
    neg=0; rmax=0; cnt=0; cross=0
    for M1 in KT.mats('mid',b,Wv):
        for r in M2:
            s=(M1@r)[KT.I1]
            if np.abs(s).max()==0: continue
            k=s[4:6]; p=s[7:9]
            if np.abs(k).max()>1e-9*np.abs(s).max():
                cnt+=1; neg+= k[0]<=0; rmax=max(rmax,abs(k[1])/abs(k[0])*Wv/max(b,c)) if k[0]!=0 else 9e9
            if np.abs(k).max()>0 and np.abs(p).max()>0: cross+=1
    print(f'b={b} c={c} W={Wv}: tails with s_K != 0: {cnt}; s_K1 <= 0: {neg}; max |s_K2/s_K1| * W/max(b,c) = {rmax:.3f}; both s_K and s_P nonzero: {cross}')
