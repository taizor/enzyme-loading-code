"""Number of distinct critical cores (product of the W-factors with a positive root) in a scan pickle.
Usage: casc_assign_unsafe_core.py scan.pkl [T]"""
import sys, pickle, sympy as sp
def cores(scan, T=4):
    n = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{i}": n[i] for i in range(T)}; loc["W"] = W; out = set()
    for k in pickle.load(open(scan, "rb"))["crit"]:
        _, fl = sp.factor_list(sp.expand(sp.sympify(k, locals=loc))); c = 1
        for f, e in fl:
            if not f.has(W): continue
            cs = sp.Poly(f, W).all_coeffs()
            if cs[0].could_extract_minus_sign(): cs = [-x for x in cs]; f = -f
            if all(all(y > 0 for y in sp.Poly(sp.expand(x), *n).coeffs()) for x in cs if x != 0): continue
            c *= f
        out.add(sp.expand(c))
    return out
if __name__ == "__main__":
    C = cores(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 4); print(len(C))
    for c in C: print("  ", sp.factor(c))
