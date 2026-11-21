"""OR-combine c1 record pickles (per U part and similarity index) and write the still-failing keys.
Usage: ksp_k3b_merge.py out_bad.pkl rec1.pkl rec2.pkl ...   (records from different W-domains of the same family/parity)"""
import sys, pickle
out, recs = sys.argv[1], [pickle.load(open(f, "rb")) for f in sys.argv[2:]]
base = recs[0]; comb = {}
for k, r in base.items():
    acc = list(r)
    for R in recs[1:]:
        if k in R: acc = [x or y for x, y in zip(acc, R[k])]
    comb[k] = acc
bad = [k for k, r in comb.items() if not all(r)]
print(f"{len(comb)} U parts, {sum(len(r) for r in comb.values())} cases; failing U parts {len(bad)}, failing cases {sum(r.count(False) for r in comb.values())}")
pickle.dump(bad, open(out, "wb"))
