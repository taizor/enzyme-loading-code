import sys, pickle, re, random
from ks_ring import *
d = pickle.load(open(sys.argv[1], "rb")); T = d["T"]; F = d["formulas"]; random.seed(5)
nt = bad = 0; ncb = badcb = 0
for i, (pat, f) in enumerate(F):
    tight = is_tight(pat, T)
    if not tight and i % 50: continue
    vals = {}
    def val(s):
        if s not in vals: vals[s] = random.uniform(-2, 2)
        return vals[s]
    Wv = 1.731; vals["W"] = Wv
    for s in set(re.findall(r"[A-Za-z]\w*", f)) | {f"k{t}_0" for t in range(T - 1)}: val(s)
    fv = eval(f, {}, dict(vals))
    if tight:
        nt += 1; s_, _ = sector_sum(pat, T, val, Wv); bad += abs(s_ - fv) > 1e-7 * max(1, abs(fv))
    else:
        ncb += 1; c = cb(pat, T, val, Wv); badcb += abs(c - fv) > 1e-7 * max(1, abs(fv))
print(f"T = {T}: tight {nt}, sector mismatches {bad}; sampled non-tight CB {ncb}, mismatches {badcb}")
