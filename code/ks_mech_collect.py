"""Collect critical letter sequences for every-tier sharing: for each T and target tier i, sizes with n_i = big and the
rule's argmax at i; print compact letter descriptors per tier.  Usage: ks_mech_collect.py Tmin Tmax"""
import sys, pickle
from ks_allW2 import sides, minpair
from ks_allW import num_letters
from ks_rule import forms
D = pickle.load(open("ks_tletters_vert.pkl", "rb"))
def desc(vb, subs):
    out = []
    for kind, lab in vb:
        key = [k for k in subs if k.endswith(f"_{kind}{lab}")]
        pos = tuple(subs[k] for k in sorted(key))
        out.append(f"{kind}{''.join(pos) if pos else ''}")
    kap = tuple(subs[k] for k in sorted(subs) if k.endswith("_kap"))
    return "{" + ",".join(sorted(out)) + "}" + ("k" + "".join(kap) if kap else "")
if __name__ == "__main__":
    for T in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        typ = lambda t: "first" if t == 0 else ("last" if t == T - 1 else "mid")
        for i in range(T):
            found = None
            for big in (3, 5, 8):
                ns = [1] * T; ns[i] = big
                f = forms(ns)
                if f.index(max(f)) == i and all(f[i] > f[j] + 1e-6 for j in range(T) if j != i): found = ns; break
            if not found: print(f"T={T} tier {i}: no size found"); continue
            ns = found; FL = [num_letters(typ(t), ns[t]) for t in range(T)]
            M = max(forms(ns))
            v, sl, r, sr = sides(ns, M * (1 - 1e-4), FL); _, a, b = minpair(v, r); seq = sl[a] + sr[b]
            print(f"T={T} tier {i} ns={ns}: " + " | ".join(desc(*D[typ(t) + '_prov'][li]) for t, li in enumerate(seq)), flush=True)
