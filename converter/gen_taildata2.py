# Phase 08: EnzymeLoadingLean/TailData2.lean (hint for EL.TailCov.uses_p): for each K class j the first tail class whose
# mirrored P row (p, q2, q1) is K class j.  Untrusted; the kernel checks it in TailMisc.uses_p.
# Usage: python3 -I converter/gen_taildata2.py <tails.pkl from converter/tail_hints.py> EnzymeLoadingLean/TailData2.lean
import pickle, sys
d=pickle.load(open(sys.argv[1],'rb')); T=d['T']; reps=d['reps']
Kc={}; kR=[]
for k,p in enumerate(reps):
    row=T[p][3:6]
    if any(row) and row not in Kc: Kc[row]=len(kR); kR.append(k)
use=[None]*len(kR)
for k,p in enumerate(reps):
    pr=(T[p][6],T[p][8],T[p][7])
    if any(pr) and use[Kc[pr]] is None: use[Kc[pr]]=k
L=['/- Phase 08: hint for EL.TailCov.uses_p: for each K class j a class whose mirrored P row is j (untrusted) -/','namespace EL.TailData','']
parts=[use[i:i+100] for i in range(0,len(use),100)]
for j,p in enumerate(parts): L.append(f'def pUse_{j} : List Nat := [' + ','.join(map(str,p)) + ']')
L.append('def pUseC : List (List Nat) := [' + ', '.join(f'pUse_{j}' for j in range(len(parts))) + ']')
L+=['','end EL.TailData']
open(sys.argv[2],'w').write('\n'.join(L)+'\n')
