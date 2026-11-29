"""OR-combine c1 record pickles (per U part and similarity index) and write the still-failing keys.
Usage: ksp_k3b_merge.py out_bad.pkl rec1.pkl rec2.pkl ...   (records from different W-domains of the same family/parity)

The first record is the full run: its keys are the U parts of the family (the expected set).  The later records come
from runs restricted (ONLY=...) to keys that were still failing, so their keys must be a subset of the first record's.
Every record must give, for a key, one Boolean per similarity index, exactly SIMS of them (default 2), so an empty or short list is refused.
Any violation stops the merge with a nonzero exit status, so that no key or similarity index can be dropped silently.
The last line reports the merged counts; a family is certified when it reads 'failing U parts 0, failing cases 0'."""
import os, sys, pickle
out, files = sys.argv[1], sys.argv[2:]
if not files:
    sys.exit("ksp_k3b_merge.py: no record files")
recs = [pickle.load(open(f, "rb")) for f in files]
for f, R in zip(files, recs):
    if not isinstance(R, dict) or not all(isinstance(v, (list, tuple)) and all(isinstance(x, bool) for x in v) for v in R.values()):
        sys.exit(f"ksp_k3b_merge.py: {f} is not a record (key -> list of Booleans)")
base = recs[0]
if not base:
    sys.exit(f"ksp_k3b_merge.py: the full record {files[0]} is empty")
SIMS = int(os.environ.get("SIMS", "2"))       # similarity indices per U part (2 in every family of Propositions 133-146)
for f, R in zip(files, recs):
    bad_len = [k for k, v in R.items() if len(v) != SIMS]
    if bad_len:
        sys.exit(f"ksp_k3b_merge.py: {f}: key {bad_len[0]} has {len(R[bad_len[0]])} similarity entries, expected {SIMS}")
for f, R in zip(files[1:], recs[1:]):
    extra = set(R) - set(base)
    if extra:
        sys.exit(f"ksp_k3b_merge.py: {f} has {len(extra)} keys outside the full record {files[0]}, e.g. {next(iter(extra))}")
    for k, v in R.items():
        if len(v) != len(base[k]):
            sys.exit(f"ksp_k3b_merge.py: key {k} has {len(v)} similarity entries in {f} but {len(base[k])} in {files[0]}")
comb = {}
for k, r in base.items():
    acc = list(r)
    for R in recs[1:]:
        if k in R:
            acc = [x or y for x, y in zip(acc, R[k])]
    comb[k] = acc
bad = [k for k, r in comb.items() if not all(r)]
print(f"checked: {len(files)} records, every key of the later records in the full record, {SIMS} similarity entries per key")
print(f"{len(comb)} U parts, {sum(len(r) for r in comb.values())} cases; failing U parts {len(bad)}, failing cases {sum(r.count(False) for r in comb.values())}")
pickle.dump(bad, open(out, "wb"))
