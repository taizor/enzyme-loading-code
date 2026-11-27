"""Size-free unsafe side for the 3-tier single-phosphatase cascade (A -> B -> C, one phosphatase P on all tiers).
For each mechanism F_k: (1) the target monomial's universal coefficient, at the symbolic vertex positions, equals W - F_k;
(2) with the weight w (special species as listed, every other variable -c), every monomial of the generic support other than
the target has smaller weight.  Then x = exp(tau w), tau -> inf gives -det ~ (W - F_k) e^{tau w(T)} < 0 for W < F_k."""
import itertools, sympy as sp
from casc_hull import load, W
d, T, F, sig = load("casc_T3_PPP.pkl")
n0, n1, n2 = sp.symbols("n0 n1 n2", positive=True); ns = (n0, n1, n2)
FS = dict(F1=(n2 + 1) * ((n0 + 1) * (n1 + 1) - 2), F2=(n2 + 1) * (n1 * (n0 + 2) - 1),
          F3=n2 * ((n0 + 2) * (n1 + 1) - 2) - 1, F4=n2 * ((n0 + 2) * n1 + 2) - 1)
# symbolic positions (unshifted) per tier for the two combos: (x_i, p_i, q_i, kappa) as functions of index i
def pos_mixed(t, i):
    return [(i, i, i - 1, n0), (-i, -i, -i - 2, -n1), (i, i + 1, i - 1, None)][t]
def pos_fwd(t, i):
    return [(i, i, i - 1, n0), (i, i, i - 1, n1), (i, i, i, None)][t]
TOP2 = n2 - 1
MECH = {
  "F1": (pos_mixed, {("X", 0, 0): 2, ("KX", 0, 0): 1, ("KX", 1, 0): 1, ("KX", 2, "top"): 0, ("PX", 2, 0): -1}, -2),
  "F2": (pos_mixed, {("u", "E1"): 2, ("X", 1, 0): 2, ("KX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 2, 0): 0}, -2),
  "F3": (pos_mixed, {("u", "E1"): 2, ("X", 2, "N"): 2, ("PX", 2, 0): 1, ("KX", 1, 0): -1, ("PX", 0, 0): 0}, -2),
  "F4": (pos_fwd, {("u", "E1"): 3, ("X", 2, 0): 3, ("PX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 1, 0): -1}, -3)}
def idx(i): return {"top": n2 - 1, "N": n2}.get(i, i)
def coef_at(c, mono_assign, posf):
    sub = {}
    for sym in c.free_symbols - {W}:
        s = str(sym)
        if s[0] == "k": t = int(s[1:]); sub[sym] = posf(t, 0)[3]; continue
        kind = {"x": "X", "p": "KX", "q": "PX"}[s[0]]; t, lab = map(int, s[1:].split("_"))
        i = idx(mono_assign[(kind, t, lab)]); x, p, q, _ = posf(t, i)
        sub[sym] = {"X": x, "KX": p, "PX": q}[kind]
    return sp.expand(c.subs(sub))
for k, (posf, spec, other) in MECH.items():
    wT = sum(spec.values()); target = sorted(spec)
    # (1) coefficient of the target
    found = None
    for m, c in F:
        vs = sorted(set(v for v in m), key=str)
        if len(m) != 5 or len(vs) != 5: continue
        for perm in itertools.permutations(target):
            asg = {}; ok = True
            for v, s in zip(vs, perm):
                if (v[0] == "u") != (s[0] == "u") or (v[0] != "u" and (v[0], v[1]) != (s[0], s[1])) or (v[0] == "u" and v != s): ok = False; break
                if v[0] != "u": asg[v] = s[2]
            if ok:
                val = coef_at(c, asg, posf); found = val; break
        if found is not None: break
    ok1 = found is not None and sp.expand(found - (W - FS[k])) == 0
    # (2) weight uniqueness over the generic support
    bad = []
    for m, c in F:
        labs = sorted(set(m), key=str); mult = {v: m.count(v) for v in labs}
        choices = []
        for v in labs:
            opts = [("other", None)]
            for s in spec:
                if (v[0] == "u" and v == s) or (v[0] != "u" and s[0] == v[0] and s[1] == v[1]): opts.append(("spec", s))
            choices.append(opts)
        for ch in itertools.product(*choices):
            used = [s for kind_, s in ch if kind_ == "spec"]
            if len(used) != len(set(used)): continue
            wt = sum(mult[v] * (spec[s] if kind_ == "spec" else other) for v, (kind_, s) in zip(labs, ch))
            is_target = all(kind_ == "spec" for kind_, _ in ch) and sorted(s for _, s in ch) == target and all(mult[v] == 1 for v in labs)
            if wt >= wT and not is_target: bad.append((m, ch, wt))
    print(f"{k}: coef(T) at the vertex = {sp.factor(found) if found is not None else None}  (= W - F_k: {ok1});"
          f" w(T) = {wT}; competing monomials with weight >= w(T): {len(bad)}")
    for b in bad[:5]: print("     ", b)
