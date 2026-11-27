"""Cross-check of Lemma 46 at T = 5, 6 without universal formulas: for sampled matchable patterns, the numeric
Cauchy-Binet coefficient (kshare_univ.numeric, original coordinates) equals the block-Laplace sum in ring coordinates;
non-tight patterns have exactly one (parallel) term; tight ones match the 4-sector formula.  Usage: ks_blocks_T56.py T N"""
import sys, random, itertools, numpy as np
import kshare_univ as U
from kshare_gen import gen
from ks_blocks import block_sum
from ks_ring import is_tight, sector_sum
T = int(sys.argv[1]); N = int(sys.argv[2]); Sx = U.setup(T, {0, T - 1}); random.seed(9); np.random.seed(9)
pats = []
for i, p in enumerate(gen(Sx)):
    if random.random() < 0.002: pats.append(p)
    if len(pats) >= 4 * N: break
random.shuffle(pats); tight = [p for p in pats if is_tight(p, T)][:N // 2]; other = [p for p in pats if not is_tight(p, T)][:N // 2]
bad = 0; multi = 0; badsec = 0; nz = 0
for p in tight + other:
    vals = {}; Wv = 1.437
    rows = U.Rows(Sx, num=vals)
    c = U.numeric(Sx, p, rows, Wv)
    def val(s):
        if s not in vals: vals[s] = np.random.uniform(-3, 3)
        return vals[s]
    b, terms = block_sum(p, T, val, Wv)
    if abs(b - c) > 1e-7 * max(1, abs(c)): bad += 1
    if abs(c) > 1e-9: nz += 1
    if not is_tight(p, T) and len(terms) > 1: multi += 1
    if is_tight(p, T):
        s_, _ = sector_sum(p, T, val, Wv)
        if abs(s_ - c) > 1e-7 * max(1, abs(c)): badsec += 1
print(f"T = {T}: {len(tight)} tight + {len(other)} non-tight sampled patterns ({nz} nonzero): block mismatches {bad}, "
      f"non-tight with more than one term {multi}, sector mismatches {badsec}")
