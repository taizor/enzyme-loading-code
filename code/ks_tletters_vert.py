"""Vertex letters (6x6 matrices with entries in n, W) for every-tier sharing.  Output ks_tletters_vert.pkl"""
import pickle, itertools, collections, sympy as sp
from ks_tletters import W, n
d = pickle.load(open("ks_tletters_sym.pkl", "rb")); out = {}
for typ, lst in d.items():
    seen = set(); letters = []; prov = []
    for vb, M in lst:
        fs = sorted(set().union(*[e.free_symbols for e in M.values()]) - {W}, key=str)
        if typ == "first":
            subs = [dict(zip(fs, v)) for v in itertools.product((0, n), repeat=len(fs))]
        else:
            grp = collections.defaultdict(dict)
            for f in fs: grp[str(f)[3:]][str(f)[:2]] = f
            keys = sorted(grp); subs = []
            for corners in itertools.product(((0, 0), (n, 0), (0, n)), repeat=len(keys)):
                s = {}
                for k, (c0, c1) in zip(keys, corners):
                    if "y0" in grp[k]: s[grp[k]["y0"]] = c0
                    if "y1" in grp[k]: s[grp[k]["y1"]] = c1
                subs.append(s)
        for s in subs:
            L = tuple(sorted((k, sp.expand(e.subs(s))) for k, e in M.items()))
            L = tuple((k, e) for k, e in L if e != 0)
            if not L: continue
            key = str(L)
            if key in seen: continue
            seen.add(key); letters.append(dict(L)); prov.append((vb, {str(k): str(v) for k, v in s.items()}))
    out[typ] = letters; out[typ + '_prov'] = prov; print(typ, len(letters), "vertex letters", flush=True)
pickle.dump(out, open("ks_tletters_vert.pkl", "wb"))
