"""v3 (argmin-restricted tau-cases) records: per case OR over domains/bounds, then AND over cases.
Usage: ksp_core_d_merge3.py JPAR TPAR [write-per-case-residuals]"""
import sys, os, glob, pickle
jp, tp = sys.argv[1], sys.argv[2]; O = os.environ.get("OUT", "out")
cases = ["ee0", "ef0", "fe0", "ff0", "f110", "f111", "f112", "ff10", "ff11", "ff12"] if jp == "odd" else ["e10", "ef0", "f10", "ff0", "fe1", "ff10", "ff11", "ff12"]
tot = None; per = {}
for c in cases:
    acc = None; fs = glob.glob(f"{O}/drec_gen_kU_0_4_{jp}{tp}_*_{c}_new_0_1_v3*_cpl.pkl")
    for f in fs:
        R = pickle.load(open(f, "rb"))
        if acc is None: acc = {k: list(v) for k, v in R.items()}
        else:
            for k, v in R.items(): acc[k] = [x or y for x, y in zip(acc[k], v)] if k in acc else list(v)
    bad = sorted(k for k, v in (acc or {}).items() if not all(v)); per[c] = (len(fs), len(bad))
    pickle.dump(bad, open(f"{O}/d3bad_{jp}{tp}_{c}.pkl", "wb"))
    if acc is None: continue
    tot = {k: list(v) for k, v in acc.items()} if tot is None else {k: [x and y for x, y in zip(tot[k], acc.get(k, [False, False]))] for k in tot}
print(jp, tp, per, "| all cases: failing U parts", sum(not all(v) for v in tot.values()))
