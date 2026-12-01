import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..'))
from prefix_loader import prefix_src
# completeness of the kind-(d1) base enumeration: every (PARAM, parities, segment modes, J1, NOX) that a word can realize is a base
exec(prefix_src("audit_cover_sem2.py", "tot = collections.Counter()"))
have = {tuple(sorted((k, v) for k, v in dict(kb).items() if k != "BFREE")) for kb in BB}
need = set()
def modes(ending, a_par_eq):   # segment of tiers a..b with b of parity `ending`; a_par_eq: start index has the parity of the end?
    return ["empty_or"] if False else None
for T in ("odd", "even"):
    for J in ("odd", "even"):
        for j1 in ((False, True) if J == "odd" else (False,)):
            for m in ("one_" + T, "multi_" + T[0]):                         # PARAM I: S2 = j+2..L-1 (nonempty since j <= L-3)
                if m.startswith("one") and J != T: continue                  # one tier iff j = L-3, which has the parity of T
                for nox in ((False, True) if (T == "odd" and J == "odd") else (False,)):
                    d = dict(PARAM="I", JPAR=J, TPAR=T, S2MODE=m)
                    if j1: d["J1"] = "1"
                    if nox: d["NOX"] = "1"
                    need.add(tuple(sorted(d.items())))
            for Fp in ("odd", "even"):
                e1 = "even" if Fp == "odd" else "odd"
                for m1 in ("empty", "one_" + e1, "multi_" + e1[0]):
                    if m1 == "empty" and Fp != J: continue                    # s = j+2
                    if m1.startswith("one") and Fp == J: continue             # s = j+3
                    for m2 in ("empty", "one_" + T, "multi_" + T[0]):
                        if m2 == "empty" and Fp != T: continue                # s = L-1
                        if m2.startswith("one") and Fp == T: continue         # s = L-2
                        for nox in ((False, True) if (T == "odd" and Fp == "even") else (False,)):
                            d = dict(PARAM="II", JPAR=J, FPAR=Fp, TPAR=T, S1MODE=m1, S2MODE=m2)
                            if j1: d["J1"] = "1"
                            if nox: d["NOX"] = "1"
                            need.add(tuple(sorted(d.items())))
print("needed", len(need), "have", len(have), "missing", len(need - have), "extra", len(have - need))
for t in sorted(need - have): print("MISSING", dict(t))
for t in sorted(have - need): print("EXTRA", dict(t))
