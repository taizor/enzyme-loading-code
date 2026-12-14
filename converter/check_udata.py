#!/usr/bin/env python3
"""Python-side alignment: the U-part data in EnzymeLoadingLean/Batch/Data*.lean decode to exactly the polynomials of
the keys of certificates/s88_cert.json.gz listed in selection/SELECTION.tsv (same id, same key, all 50 present)."""
import glob, re, sys
import sympy as sp
a, b, c, W = sp.symbols('a b c W'); V = (a, b, c, W); SH = 72057594037927936
sel = {l.split('\t')[0]: l.rstrip('\n').split('\t')[-1] for l in list(open('selection/SELECTION.tsv'))[1:]}


def dec(lst):
    tot = 0
    for n in (int(t) for t in lst.split(',') if t.strip()):
        e, r = n % SH, n // SH
        co = -(r // 2) if r % 2 else r // 2
        mon = 1
        for i in range(7):
            k = (e // 256 ** i) % 256
            assert i < 4 or k == 0
            if k: mon *= V[i] ** k
        tot += co * mon
    return sp.expand(tot)


seen, bad = {}, []
for f in sorted(glob.glob('EnzymeLoadingLean/Batch/Data*.lean')):
    for m in re.finditer(r'def (U\d+) : UEntry := \{ id := "(U\d+)", d := \{ sf := decodeP \[([^\]]*)\], s1 := decodeP \[([^\]]*)\], s2 := decodeP \[([^\]]*)\]', open(f).read()):
        uid, uid2 = m.group(1), m.group(2)
        key = sel[uid]
        ref = [sp.expand(sp.sympify(x, locals={'a': a, 'b': b, 'c': c, 'W': W})) for x in key.split('|')]
        ok = uid == uid2 and all(sp.expand(dec(m.group(3 + i)) - ref[i]) == 0 for i in range(3))
        if not ok or uid in seen: bad.append(uid)
        seen[uid] = f
print(f'entries {len(seen)}, expected {len(sel)}, missing {sorted(set(sel) - set(seen))}, bad {bad}')
sys.exit(0 if not bad and set(seen) == set(sel) else 1)
