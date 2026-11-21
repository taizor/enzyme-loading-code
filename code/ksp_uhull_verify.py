"""Re-checks every certificate in ksp_uhull_sym.pkl from scratch: order (generators certified before use), and the
coefficient test for D, lam, mu, nu.  The certificates are also stored in ksp_uhull_cert.json (indices into ksp_uhull.keys, which needs ksp_alltails.pkl
from ksp_alltails.py).  Usage: ksp_uhull_verify.py"""
import pickle, ksp_uhull as H
from ksp_uhull_sym import sgn, det
import json, os
if os.path.exists("ksp_uhull_sym.pkl"): d = pickle.load(open("ksp_uhull_sym.pkl", "rb"))
else:
    j = json.load(open("ksp_uhull_cert.json")); d = {"vert": j["vert"], "cert": {k: (a, b) for k, a, b in j["cert"]}, "cert2": {k: (a, b) for k, a, b in j["cert2"]}}
keys = H.keys; known = set(d["vert"]); bad = 0; n = 0
for name in ("cert", "cert2"):
    for k, (i, j) in d[name].items():          # dicts keep insertion order = order of certification
        if i not in known or j not in known: bad += 1; print("order", k)
        sk, si, sj = keys[k], keys[i], keys[j]; D = det(si[1:], sj[1:]); sD = sgn(D)
        n1 = det(sk[1:], sj[1:]); n2 = det(si[1:], sk[1:]); n3 = sk[0] * D - n1 * si[0] - n2 * sj[0]
        if sD in (None, 0) or not all(sgn(e) in (sD, 0) for e in (n1, n2, n3)): bad += 1; print("test", k)
        n += 1
        if name == "cert2": known.add(k)
    if name == "cert": known |= set(d["cert"])
print(f"{n} certificates re-checked, {len(d['vert'])} vertex tails, {len(keys)} U parts in all; failures: {bad}; uncovered: {len(set(range(len(keys))) - known)}")
