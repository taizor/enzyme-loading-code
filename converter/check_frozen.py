#!/usr/bin/env python3
"""Phase 03 (A2): alignment with the frozen v2.31 certificate data, read directly from the archived code ZIP.

Chain checked here (Python side; it is NOT a Lean proof of semantic correspondence):
  v2.31 code ZIP (SHA-256 pinned) -> review/certificates/s88_cert.json.gz (SHA-256 recorded)
  -> each selected key is a U part of the file with mode 'base'
  -> the Lean U-part data (Batch/Data*.lean) decode to the key polynomials
  -> the Lean multiplier data (Batch/Data*.lean) equal the conversion of the certificate's multipliers.
The Lean side then proves (kernel) the statement stmt (uOf d) from these data (batch_C1); U001 is also tied to the
Phase 01 statement by the kernel (U001_is_phase01).
usage: python3 converter/check_frozen.py PATH/enzyme-loading-code-v2.31.zip   (exit 1 on any mismatch)
"""
import gzip, hashlib, io, json, math, re, sys, zipfile
import sympy as sp
ZIP_SHA = 'f971dd7f27f26183d0b92a7ac18c83176671204114e9dcb2ccd90a4da271f202'
zpath = sys.argv[1]
zsha = hashlib.sha256(open(zpath, 'rb').read()).hexdigest()
assert zsha == ZIP_SHA, f'code ZIP SHA-256 {zsha} != pinned {ZIP_SHA}'
z = zipfile.ZipFile(zpath)
raw = z.read('enzyme-loading-code-v2.31/review/certificates/s88_cert.json.gz')
cert = json.load(gzip.open(io.BytesIO(raw), 'rt'))['u']
a, b, c, W = sp.symbols('a b c W'); V = (a, b, c, W); SH = 72057594037927936
MONO = ['[]'] + ['[' + ','.join(['0'] * i + ['1']) + ']' for i in range(7)]


def dec(lst):
    tot = 0
    for n in (int(t) for t in lst.split(',') if t.strip()):
        e, r = n % SH, n // SH
        co = -(r // 2) if r % 2 else r // 2
        mon = 1
        for i in range(7):
            k = (e // 256 ** i) % 256
            if k: mon *= V[i] ** k
        tot += co * mon
    return sp.expand(tot)


def ms_lean(cv):
    out = []
    for todd in (0, 1):
        for mult in cv['cert'][todd]:
            D = 1
            for _, nu, de in mult:
                D = D * de // math.gcd(D, de)
            out.append(f'({D}, [' + ', '.join(f'({g // 8}, {nu * D // de}, {MONO[g % 8]})' for g, nu, de in mult) + '])')
    return '[' + ', '.join(out) + ']'


import os
sel = [l.rstrip('\n').split('\t') for l in open(os.environ.get('SEL', 'selection/SELECTION.tsv'))][1:]
heavy = set(open('selection/HEAVY.txt').read().split())
src = ''.join(open(f'EnzymeLoadingLean/Batch/Data{i}.lean').read() for i in range(1, 6))
out = ['id\tin_frozen_file\tmode\tudata_equals_key\tmultipliers_equal\tlean_kernel_status']
bad = 0
for r in sel:
    uid, key = r[0], r[-1]
    cv = cert.get(key)
    m = re.search(rf'def {uid}d : UData := \{{ sf := decodeP \[([^\]]*)\], s1 := decodeP \[([^\]]*)\], s2 := decodeP \[([^\]]*)\] \}}', src)
    mm = re.search(rf'def {uid}ms : List \(Nat × List \(Nat × Nat × Mono\)\) := (.*)\n', src)
    ref = [sp.expand(sp.sympify(x, locals={'a': a, 'b': b, 'c': c, 'W': W})) for x in key.split('|')]
    ud = bool(m) and all(sp.expand(dec(m.group(i + 1)) - ref[i]) == 0 for i in range(3))
    me = bool(mm) and cv is not None and mm.group(1).strip() == ms_lean(cv)
    ok = cv is not None and cv['mode'] == 'base' and ud and me
    bad += not ok
    out.append(f'{uid}\t{cv is not None}\t{cv["mode"] if cv else "-"}\t{ud}\t{me}\t{"not checked (out of memory)" if uid in heavy else "certified (batch_C1)"}')
open('selection/FROZEN_CERTIFICATE_ALIGNMENT.tsv', 'w').write('\n'.join(out) + '\n')
print(f'code ZIP {zsha[:16]}..., s88_cert.json.gz sha256 {hashlib.sha256(raw).hexdigest()}; {len(sel)} selected, {bad} mismatches')
sys.exit(1 if bad or len(sel) != 50 else 0)
