#!/usr/bin/env python3
"""Phase 10: write EnzymeLoadingLean/ULowData.lean from the (untrusted) Python search results
(crude2_*.pkl from ulow_crude_search.py, sided_pass.pkl from ulow_sided_search.py; give their directory as
the first argument, default the current directory).
Every listed class is rechecked by the Lean kernel (ULowA/B/C, uclsOK)."""
import pickle, sys, glob
d = sys.argv[1] if len(sys.argv) > 1 else '.'
s = set()
for f in glob.glob(d + '/crude2_*.pkl'): s |= set(pickle.load(open(f, 'rb')))
s |= set(pickle.load(open(d + '/sided_pass.pkl', 'rb')))
L = sorted(s); ch = [L[i:i + 20] for i in range(0, len(L), 20)]
out = ['/- Phase 10 (C): the U classes (index u = U class - 1) selected by the Python exploration for the low-dimensional',
       '   test (crude or sided); untrusted list: each member is checked by the kernel in ULowA/B/C (uclsOK). -/',
       'namespace EL.ULowData', '']
out += [f'def ch_{j} : List Nat := [{",".join(map(str, c))}]' for j, c in enumerate(ch)]
out += ['def chunks : List (List Nat) := [' + ', '.join(f'ch_{j}' for j in range(len(ch))) + ']',
        'def passList : List Nat := chunks.flatten', '', 'end EL.ULowData']
open(sys.argv[2] if len(sys.argv) > 2 else 'EnzymeLoadingLean/ULowData.lean', 'w').write('\n'.join(out) + '\n')
print(len(L), len(ch))
