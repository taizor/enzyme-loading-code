"""The three steady states of the MAPK switch: the values of the table in the MAPK section.

Usage: python3 mapk_table.py counterexample_mapk_thermo.json

Finds the saddle (the stored state), integrates from both sides of its unstable direction to the two stable
states, exactly as the first, floating-point part of mapk_rational_certificate.py (which certifies the three
states in exact rational arithmetic), and prints for each state the free ERKpp fraction of total ERK, the loading
of the shared phosphatase P and the largest real part of the eigenvalues on the stoichiometric class.
Floating point; the certified statements are those of mapk_rational_certificate.py.
"""
from prefix_loader import prefix_src
import sys
import numpy as np

src = prefix_src(__file__.replace('mapk_table.py', 'mapk_rational_certificate.py'), '# exact rational box')
sys.argv = [sys.argv[0], sys.argv[1] if len(sys.argv) > 1 else 'counterexample_mapk_thermo.json']
exec(src)   # defines names, idx, xn, Bn, zn, jac, roots (saddle first, then the two integrations)

erk = ['K', 'Kp', 'Kpp', 'KKpp:K', 'KKpp:Kp', 'P:Kpp', 'P:Kp']
pc = [n for n in names if n.startswith('P:')]
rowsout = []
for z in roots:
    x = xn + Bn @ (z - zn)
    lead = max(np.linalg.eigvals(jac(z)).real)
    rowsout.append((x[idx['Kpp']] / sum(x[idx[n]] for n in erk), sum(x[idx[n]] for n in pc) / x[idx['P']], lead))
lab = {0: 'Saddle'}
for k in (1, 2):
    lab[k] = 'Off' if rowsout[k][0] < rowsout[3 - k][0] else 'On'
order = [k for k in (1, 2) if lab[k] == 'Off'] + [0] + [k for k in (1, 2) if lab[k] == 'On']
for k in order:
    f, l, e = rowsout[k]
    print(f'TABLE {lab[k]:6s} free ERKpp/total ERK {100 * f:.2g} %   P bound/free {l:.3g}   leading eigenvalue {e:+.2g}')
