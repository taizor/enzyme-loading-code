"""Corner words: the canonical target of every form of Conjecture 64 at its start corner (ksp_start_corners.py), evaluated
as a word of symbolic 20-state tier letters (ksp_tletters.py) and compared with the form.  Usage: ksp_corner_words.py Tmin Tmax"""
import sys, ast, subprocess, sympy as sp
import ksp_tletters as TL
W = sp.Symbol("W")
def jobs(T):
    out = subprocess.run([sys.executable, "ksp_start_corners.py", str(T)], capture_output=True, text=True).stdout
    for line in out.strip().split("\n"):
        spec, st, Q = line.split("\t"); yield spec, ast.literal_eval(st), Q
def tier_vars(T, spec):
    i, base, k, f = spec.split(";"); base = base.split(","); k, f = int(k), int(f)
    tv = {t: [] for t in range(T)}
    for t in range(T):
        tv[t].append({"X": ("X", f"x{t}_1"), "C0": ("C0", f"c0{t}_1"), "FC": ("FC", f"f{t}_1")}[base[t]])
    tv[k].append(("C1", f"c1{k}_1")); tv[f].append(("FC", f"f{f}_1"))
    return tv
def corner_letters(T, spec, st, n):
    L = T - 1; tv = tier_vars(T, spec); out = []
    for t in range(T):
        typ = TL.tier_type(t, L)
        kap = None if typ == "last" else tuple(c * n[t] for c in st[f"k{t}"])
        opts = [TL.vecs(typ, kind, tuple(c * n[t] for c in st[h]), kap, W) for kind, h in tv[t]]
        out.append(TL.letter(typ, opts, W, keys=[h for _, h in tv[t]]))
    return out
if __name__ == "__main__":
    for T in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        n = sp.symbols(f"n0:{T}"); loc = {f"n{t}": n[t] for t in range(T)}; loc["W"] = W; res = []
        for spec, st, Q in jobs(T):
            v = sp.expand(TL.word_value(corner_letters(T, spec, st, n)))
            Qe = sp.expand(sp.sympify(Q, locals=loc))
            res.append("=" if sp.expand(v - Qe) == 0 else ("-" if sp.expand(v + Qe) == 0 else "x"))
        print(f"T = {T}: corner words vs forms {''.join(res)}", flush=True)
