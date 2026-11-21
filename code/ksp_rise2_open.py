"""The U parts left open by the cone certificates of ksp_rise2_cert.py: prove (C1) for each directly with
ksp_uvert3_sym.test_vertex (both parities).  Updates ksp_rise2_cert.pkl with "direct": {k: (even, odd)}.
Usage: ksp_rise2_open.py"""
import sys, pickle
sys.argv = ["x"]
import ksp_fl as F, ksp_uvert3_sym as M
d = pickle.load(open("ksp_uhull2.pkl", "rb")); U = [[F.CTX.from_dict(x) for x in u] for u in d["U"]]
C = pickle.load(open("ksp_rise2_cert.pkl", "rb")); direct = {}; left = []
for k in C["open"]:
    r = (M.test_vertex(U[k], True), M.test_vertex(U[k], False)); direct[k] = r
    if not (r[0] and r[1]): left.append(k); print("  still open:", k, r, [str(e) for e in U[k]], flush=True)
C["direct"] = direct; C["open2"] = left; pickle.dump(C, open("ksp_rise2_cert.pkl", "wb"))
print(f"{len(C['open'])} open U parts: {len(C['open']) - len(left)} proved directly, {len(left)} left")
