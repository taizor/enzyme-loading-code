"""Mechanism records (letter-rule target of Theorem 29) for every critical word, plus R (the Q_T target of Theorem 29:
X0 KX0 | KX on every middle tier | KX, PX on the last tier), in the format of unsafe_superset.py.
Usage: mech_rule_pkl.py T words_crit_log"""
import sys, pickle, re
T = int(sys.argv[1]); out = {}
def target(word):
    lets = word.split(); di = lets.index("d"); tl = [x for x in lets if x != "d"]; bt = di
    E0 = [("X", 1), ("KX", 1)] if di == 0 else [("u", 0), ("PX", 1)]
    mids = []
    for t in range(1, T - 1):
        Lt = tl[t - 1]; mids.append("X" if t == bt else ("PX" if Lt == "f" else "KX"))
    EL = [("X", 1), ("PX", 1)] if bt == T - 1 else [("KX", 1), ("PX", 1)]
    return E0, mids, EL
for line in open(sys.argv[2]):
    mm = re.match(r"  (?!dominated)(.+?)\s+(unique max at|NEVER)", line)
    if mm:
        w = mm.group(1).strip()
        if T % 2 == 0 and w == " ".join(["d", "m"] + ["g", "m"] * ((T - 2) // 2)): continue   # below R_T
        E0, mids, EL = target(w); out[w] = dict(E0=E0, mids=mids, EL=EL)
if T % 2 == 0: out["R"] = dict(E0=[("X", 1), ("KX", 1)], mids=["KX"] * (T - 2), EL=[("KX", 1), ("PX", 1)])
pickle.dump(out, open(f"mech_transfer_T{T}.pkl", "wb")); print(len(out), "mechanisms:", list(out))
