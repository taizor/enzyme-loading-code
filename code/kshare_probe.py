"""Probe single target monomials for kinase sharing on T tiers without computing all universal formulas.
Two target families (from the T = 2, 3, 4 mechanisms), for a target tier i:
  odd:  u_F for every tier; X_i at the END of tier i; on every other tier t the complex C(t, 0) (route 0) at the end;
        on the last shared tier also C(t, 1) (K route) at the start.  kappa_t at 0.
  even: u_F for every tier except i; X_i at the START of tier i, F_i:X_i and kappa_i at the end; others as in 'odd'.
(Tier 0 with 0 in S has only the K route, C(0, 0) = K:X.)  The coefficient is computed symbolically (kshare_univ.symbolic)
and evaluated at that vertex; the result is factored in W and n.
Usage: kshare_probe.py T "S" [i ...]"""
import sys, sympy as sp, symengine as se
import kshare_univ as U
def target(T, S, Sx, i, fam):
    m = Sx["m"]; last = max(S); ns = sp.symbols(f"n0:{T}")
    mono = [("u", f"F{t}") for t in range(T) if not (fam == "even" and t == i)]
    vert = {}
    for t in range(T):
        n = ns[t]; end = (n,) if m[t] == 1 else (n, 0); start = (0,) if m[t] == 1 else (0, 0)
        if t == i:
            mono.append(("X", t, 1))
            if fam == "odd": vert[f"x{t}_1"] = end; vert[f"k{t}"] = start
            else:
                mono.append(("FC", t, 1)); vert[f"x{t}_1"] = start; vert[f"f{t}_1"] = end; vert[f"k{t}"] = end
        else:
            mono.append(("C", t, 0, 1)); vert[f"c0{t}_1"] = end; vert[f"k{t}"] = start
        if t == last and m[t] == 2:
            mono.append(("C", t, 1, 1)); vert[f"c1{t}_1"] = end if (fam == "even" and t == i) else start
    return tuple(sorted(mono, key=str)), vert
if __name__ == "__main__":
  T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}
  tiers = [int(x) for x in sys.argv[3:]] if len(sys.argv) > 3 else list(range(T))
  Sx = U.setup(T, S)
  for i in tiers:
    for fam in ("odd", "even"):
        mono, vert = target(T, S, Sx, i, fam)
        if len(mono) != Sx["D"]: print(f"tier {i} {fam}: {len(mono)} variables, D = {Sx['D']} (skip)"); continue
        e = U.symbolic(Sx, mono, U.Rows(Sx))
        sub = {}
        for s in e.free_symbols:
            st = str(s)
            if st == "W": continue
            head, j = st.rsplit("_", 1)
            if head in vert: sub[s] = se.sympify(str(vert[head][int(j)]))
            else: sub[s] = 0
        val = sp.factor(sp.sympify(str(se.expand(e.subs(sub)))).subs({}))
        print(f"tier {i} {fam}: {mono}\n    vertex value {val}", flush=True)
