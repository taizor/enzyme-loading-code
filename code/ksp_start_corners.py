"""Start corners (heuristic, from the T = 4..8 corners) for the canonical targets of Conjecture 64; the corner search
in ksp_unsafe_general.py repairs up to three tiers.  Prints jobs: spec <TAB> start <TAB> Q."""
import sys, sympy as sp
from ksp_rule import all_forms
T = int(sys.argv[1]); L = T - 1; W = sp.Symbol('W'); n = sp.symbols(f'n0:{T}')
F = all_forms(list(n))
def endalt(t, anchor):   # alternation anchored at tier L-1 with value `anchor`
    other = (0, 0) if anchor == (0, 1) else (0, 1)
    return anchor if (L - 1 - t) % 2 == 0 else other
for i, (b, d) in enumerate(F):
    Q = sp.expand((W + 1)**2 - b * (W + 2) + d); st = {}
    if i == 0:
        spec = f"0;{','.join(['X'] + ['C0'] * (T - 1))};{L-1};{L}"
        for t in range(1, L): st[f'c0{t}_1'] = (1, 0); st[f'k{t}'] = endalt(t, (0, 0))
        st[f'c1{L-1}_1'] = (0, 0); st[f'c0{L}_1'] = (1, 0); st[f'f{L}_1'] = (0, 1)
        if st['k1'] == (0, 0): st['k0'] = (1,); st['x0_1'] = (0,)
        else: st['k0'] = (0,); st['x0_1'] = (1,)
    elif i < L:
        base = ['C0'] * T; base[i] = 'X'; spec = f"{i};{','.join(base)};{L};{L-1}"
        st['c00_1'] = (1,); st['k0'] = (0,)
        for t in range(1, L):
            alt = ((0, 1) if t % 2 == 1 else (0, 0)) if t < i else endalt(t, (0, 1))
            if t == i and T % 2 == 0: st[f'k{t}'] = (1, 0); st[f'x{t}_1'] = (0, 1) if i % 2 == 1 else (0, 0)
            elif t == i:   # odd T (from the T = 5, 7 corners found by ksp_unsafe_general): x - kappa = (n, -n [i odd])
                st[f'k{t}'] = (0, 1) if i % 2 == 1 else (0, 0); st[f'x{t}_1'] = (1, 0)
            else: st[f'c0{t}_1'] = (1, 0); st[f'k{t}'] = alt
        st[f'f{L-1}_1'] = (0, 1) if (i != L - 1 or T % 2 == 1) else (1, 0); st[f'c0{L}_1'] = (1, 0); st[f'c1{L}_1'] = (0, 0)
    elif i == L:
        if T % 2 == 1:
            base = ['C0'] * T; base[L] = 'X'; spec = f"{L};{','.join(base)};{L};{L-1}"
            st['c00_1'] = (1,); st['k0'] = (0,)
            for t in range(1, L): st[f'c0{t}_1'] = (1, 0); st[f'k{t}'] = endalt(t, (0, 1))
            st[f'f{L-1}_1'] = (0, 1); st[f'x{L}_1'] = (1, 0); st[f'c1{L}_1'] = (0, 0)
        else:
            base = ['FC'] + ['C0'] * (T - 2) + ['X']; spec = f"{L};{','.join(base)};{L-2};{L}"
            st['f0_1'] = (0,); st['k0'] = (1,)
            for t in range(1, L): st[f'c0{t}_1'] = (1, 0); st[f'k{t}'] = endalt(t, (0, 1))
            st[f'c1{L-2}_1'] = (0, 0); st[f'f{L}_1'] = (1, 0); st[f'x{L}_1'] = (0, 0)
    else:
        base = ['FC', 'FC'] + ['C0'] * (T - 3) + ['X']; spec = f"{L};{','.join(base)};{L-1};{L}"
        st['f0_1'] = (0,); st['k0'] = (1,); st['f1_1'] = (0, 0); st['k1'] = (1, 0)
        for t in range(2, L): st[f'c0{t}_1'] = (1, 0); st[f'k{t}'] = endalt(t, (0, 0))
        st[f'c1{L-1}_1'] = (0, 0); st[f'f{L}_1'] = (0, 1); st[f'x{L}_1'] = (1, 0)
    print(f"{spec}\t{st}\t{Q}")
