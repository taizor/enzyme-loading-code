"""Phase 18: the U-class mode labels from EnzymeLoadingLean/TailPart.lean (uMode_k, 100 per chunk); mode 4 = first family.
Usage: python3 mode.py <repo root>  -> mode.json {mode: [1716], ff: [the mode-4 classes, 0-based]}"""
import re, json, sys
s = open(sys.argv[1] + '/EnzymeLoadingLean/TailPart.lean').read()
ch = {int(k): [int(x) for x in v.split(',')] for k, v in re.findall(r'def uMode_(\d+) : List Nat := \[([^\]]*)\]', s)}
mode = [x for k in sorted(ch) for x in ch[k]][:1716]
json.dump({'mode': mode, 'ff': [i for i, x in enumerate(mode) if x == 4]}, open('mode.json', 'w'))
print(len(mode), sum(x == 4 for x in mode))
