"""Phase 28: the base U parts of the class that rises at L - 2 and their (C1) certificates.

    python3 -I converter/s91_u/gen_base.py <review dir of v2.31> <base list .txt> <out .lean>

The base list holds the indices (in the key order of certificates/u_parts_cert.json.gz) of one U part of each mirror
pair of base parts (the extreme rays of the cone of the non-coupled U parts).  Their certificates (8 pieces x 2
parities, multipliers of the constraints G and the piece constraints times the monomials 1, A, B, C, N0, S0, S1, w)
are copied from the certificate file of v2.31 (untrusted: Lean checks each one, EnzymeLoadingLean/S91UBase.lean).
"""
import gzip, json, math, sys
REV, BL, OUT = sys.argv[1:4]
sys.path.insert(0, REV + '/lib')
import sympy as sp
d = json.load(gzip.open(REV + '/certificates/u_parts_cert.json.gz', 'rt'))
keys = list(d.keys())
base = [int(x) for x in open(BL).read().split()]
a, b, c, W = sp.symbols('a b c W')
loc = {'a': a, 'b': b, 'c': c, 'W': W}
MONO = ['[]'] + ['[' + ', '.join(['0'] * i + ['1']) + ']' for i in range(7)]
def lpoly(e):
    e = sp.expand(e)
    if e == 0: return '[]'
    P = sp.Poly(e, a, b, c, W)
    out = []
    for mon, co in P.terms():
        ex = list(mon)
        while ex and ex[-1] == 0: ex.pop()
        out.append(f"({int(co)}, [{', '.join(map(str, ex))}])")
    return '[' + ', '.join(out) + ']'
L = ['/-', '  Phase 28: the base U parts of the class that rises at L - 2 and their (C1) certificates (copied from',
     '  certificates/u_parts_cert.json.gz of v2.31 by converter/s91_u/gen_base.py; untrusted, checked in S91UBase.lean).', '-/',
     'import EnzymeLoadingLean.S88Fast', '', 'namespace EL.S91U', 'open EL EL.S88', '']
for t, i in enumerate(base):
    k = keys[i]; v = d[k]
    assert isinstance(v, dict) and str(v['dom']) == '0', (i, v if isinstance(v, str) else v['dom'])
    sf, s1, s2 = [sp.sympify(x, locals=loc) for x in k.split('|')]
    cert = json.loads(v['cert']) if isinstance(v['cert'], str) else v['cert']
    L.append(f'/-- base part {t} (key index {i}) -/')
    L.append(f'def bU{t} : UData := ⟨{lpoly(sf)}, {lpoly(s1)}, {lpoly(s2)}⟩')
    ents = []
    for todd in (0, 1):
        for kk in range(8):
            mult = cert[todd][kk]
            D = 1
            for _, nu, de in mult: D = D * de // math.gcd(D, de)
            ents.append(f'({D}, [' + ', '.join(f'({g // 8}, {nu * D // de}, {MONO[g % 8]})' for g, nu, de in mult) + '])')
    L.append(f'def bC{t} : List (Nat × List (Nat × Nat × Mono)) := [' + ', '.join(ents) + ']')
L.append('def bUs : List UData := [' + ', '.join(f'bU{t}' for t in range(len(base))) + ']')
L.append('def bCs : List (List (Nat × List (Nat × Nat × Mono))) := [' + ', '.join(f'bC{t}' for t in range(len(base))) + ']')
L.append('\nend EL.S91U\n')
open(OUT, 'w').write('\n'.join(L))
print('written', OUT, len(base))
