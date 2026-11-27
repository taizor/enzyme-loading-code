"""Size-free unsafe sides for 3-tier cascades (generalises casc_T3_unsafe_proof.py).
For each mechanism: the target's universal coefficient at the symbolic vertex positions equals the stated polynomial,
and the target is the unique maximiser of the weight w over the generic support (all universal patterns)."""
import itertools, sympy as sp
from casc_hull import load, W
n0, n1, n2 = sp.symbols("n0 n1 n2", positive=True); N = (n0, n1, n2)
VX = {"F10m1": lambda i: (i, i, i - 1, 1), "B0m2": lambda i: (-i, -i, -i - 2, -1), "F11m1": lambda i: (i, i + 1, i - 1, 1),
      "F100": lambda i: (i, i, i, 1), "Bm1m2": lambda i: (-i, -i - 1, -i - 2, -1),
      # doubly reversed downstream tier: rung 0 at (-1,0,-2), rungs >= 1 at (-1,-1,-2); targets use p only at rung 0
      "R0first": lambda i: (-i, 0 if (isinstance(i, int) and i == 0) else -i - 1, -i - 2, -1)}
NS = [N]
def posf_of(kinds):
    def posf(t, i):
        x, p, q, sgn = VX[kinds[t]](i); return x, p, q, sgn * NS[0][t]
    return posf
def idx(t, i): return {"top": NS[0][t] - 1, "N": NS[0][t]}.get(i, i)
def coef_at(c, asg, posf):
    sub = {}
    for sym in c.free_symbols - {W}:
        s = str(sym)
        if s[0] == "k": t = int(s[1:]); sub[sym] = posf(t, 0)[3]; continue
        kind = {"x": "X", "p": "KX", "q": "PX"}[s[0]]; t, lab = map(int, s[1:].split("_"))
        x, p, q, _ = posf(t, idx(t, asg[(kind, t, lab)])); sub[sym] = {"X": x, "KX": p, "PX": q}[kind]
    return sp.expand(c.subs(sub))
def prove(path, mechs, Nsyms=None):
    NS[0] = Nsyms if Nsyms is not None else N
    d, T, F, sig = load(path)
    for name, (kinds, spec, other, expect) in mechs.items():
        posf = posf_of(kinds); wT = sum(spec.values()); target = sorted(spec, key=str); found = None
        for m, c in F:
            vs = sorted(set(m), key=str)
            if len(vs) != len(m) or len(m) != len(target): continue
            for perm in itertools.permutations(target):
                asg = {}; ok = True
                for v, s in zip(vs, perm):
                    if v[0] == "u" or s[0] == "u":
                        if v != s: ok = False; break
                    elif (v[0], v[1]) != (s[0], s[1]): ok = False; break
                    else: asg[v] = s[2]
                if ok: found = coef_at(c, asg, posf); break
            if found is not None: break
        q = sp.Poly(sp.expand(found), W) if found is not None else None
        ratio = sp.cancel(found / expect) if found is not None else None
        bad = 0
        for m, c in F:
            labs = sorted(set(m), key=str); mult = {v: m.count(v) for v in labs}
            choices = []
            for v in labs:
                opts = [("o", None)] + [("s", s) for s in spec if (v[0] == "u" and v == s) or (v[0] != "u" and s[0] == v[0] and s[1] == v[1])]
                choices.append(opts)
            for ch in itertools.product(*choices):
                used = [s for k_, s in ch if k_ == "s"]
                if len(used) != len(set(used)): continue
                wt = sum(mult[v] * (spec[s] if k_ == "s" else other) for v, (k_, s) in zip(labs, ch))
                is_t = all(k_ == "s" for k_, _ in ch) and sorted(used, key=str) == target and all(mult[v] == 1 for v in labs)
                if wt >= wT and not is_t: bad += 1
        print(f"{name}: coef(T) / expected = {sp.factor(ratio)}; w(T) = {wT}; competitors with weight >= w(T): {bad}")
a = n1 * (n0 + 2) - 1
PPP = {"F1": (("F10m1", "B0m2", "F11m1"), {("X", 0, 0): 2, ("KX", 0, 0): 1, ("KX", 1, 0): 1, ("KX", 2, "top"): 0, ("PX", 2, 0): -1}, -2, W - (n2 + 1) * ((n0 + 1) * (n1 + 1) - 2)),
       "F2": (("F10m1", "B0m2", "F11m1"), {("u", "E1"): 2, ("X", 1, 0): 2, ("KX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 2, 0): 0}, -2, W - (n2 + 1) * a),
       "F3": (("F10m1", "B0m2", "F11m1"), {("u", "E1"): 2, ("X", 2, "N"): 2, ("PX", 2, 0): 1, ("KX", 1, 0): -1, ("PX", 0, 0): 0}, -2, W - n2 * ((n0 + 2) * (n1 + 1) - 2) + 1),
       "F4": (("F10m1", "F10m1", "F100"), {("u", "E1"): 3, ("X", 2, 0): 3, ("PX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 1, 0): -1}, -3, W - n2 * ((n0 + 2) * n1 + 2) + 1)}
PQP = {"G1": (("F10m1", "B0m2", "F11m1"), {("u", "E1"): 2, ("u", "Q"): 2, ("X", 0, 0): 2, ("KX", 1, 0): 1, ("KX", 2, "top"): 0, ("PX", 2, 0): -1}, -2, W - (n2 + 1) * (n0 * (n1 + 1) - 1)),
       "G2": (("F10m1", "B0m2", "F11m1"), {("u", "E1"): 2, ("u", "Q"): 2, ("X", 1, 0): 2, ("KX", 2, "top"): 1, ("PX", 0, 0): -1, ("PX", 2, 0): 0}, -2, W - (n2 + 1) * (n1 * (n0 + 1) - 1)),
       "G3": (("F10m1", "B0m2", "F11m1"), {("u", "E1"): 2, ("u", "Q"): 2, ("X", 2, "N"): 2, ("PX", 2, 0): 1, ("KX", 1, 0): -1, ("PX", 0, 0): 0}, -2, W - n2 * ((n0 + 1) * (n1 + 1) - 1) + 1),
       "Q1": (("F10m1", "F100", "F100"), {("u", "E1"): 3, ("X", 1, 0): 3, ("X", 2, 0): 3, ("PX", 1, "top"): 1, ("PX", 2, "top"): 1, ("PX", 0, 0): -1}, -3,
              W**2 - (n0*n1*n2 + n1*n2 + n1 + n2 - 2) * W - (n0*n1*n2 + n1 + n2 - 1)),
       "Q2": (("Bm1m2", "B0m2", "F100"), {("u", "Q"): 1, ("X", 0, 0): 1, ("X", 2, 0): 1, ("KX", 0, "top"): 0, ("KX", 1, 0): 0, ("PX", 2, "top"): 0}, -1,
              W**2 - (n0*n1*n2 + n0*n2 + n0 + n2 - 2) * W - (n0*n1*n2 + n0 + n2 - 1))}
if __name__ == "__main__":
    print("== one phosphatase on A, B, C"); prove("casc_T3_PPP.pkl", PPP)
    print("== P on A and C, Q on B"); prove("casc_T3_PQP.pkl", PQP)

n0_, n1_, n2_ = n0, n1, n2
def crr_of(N, M): return W**2 - (N - 1) * (M + 2) * W - (2 * N - 1) * (M + 1)
PPQ = {"a": (("F10m1", "F100", "F10m1"), {("u", "E1"): 3, ("X", 1, 0): 3, ("X", 2, "N"): 3, ("PX", 1, "top"): 1, ("PX", 2, 0): 1, ("PX", 0, 0): -1}, -3, W - (n1 * (n0 + 2) - 1)),
       "rr": (("Bm1m2", "R0first", "F10m1"), {("X", 0, 0): 3, ("X", 2, "N"): 3, ("KX", 0, "top"): 1, ("KX", 1, 0): 1, ("PX", 2, 0): 1, ("PX", 1, "top"): -1}, -3, crr_of(n0, n1)),
       "lone": (("F10m1", "F100", "F10m1"), {("u", "Q"): 2, ("X", 2, "N"): 2, ("KX", 2, 0): 1, ("KX", 1, 0): 0, ("KX", 0, 0): -1, ("PX", 0, 0): -1}, -2, W - (n2 - 1))}
QPP = {"a": (("F10m1", "F10m1", "F100"), {("X", 0, 0): 3, ("X", 2, 0): 3, ("KX", 0, "top"): 1, ("PX", 0, 0): 1, ("PX", 2, "top"): 1, ("PX", 1, 0): -1}, -3, W - (n2 * (n1 + 2) - 1)),
       "rr": (("F10m1", "Bm1m2", "R0first"), {("X", 1, 0): 3, ("KX", 1, "top"): 1, ("KX", 2, 0): 1, ("KX", 0, "top"): -1, ("PX", 0, 0): -1, ("PX", 2, "top"): -1}, -3, crr_of(n1, n2)),
       "lone": (("F10m1", "F10m1", "F100"), {("u", "Q"): 2, ("X", 2, 0): 2, ("KX", 2, 0): 1, ("KX", 1, 0): 0, ("PX", 1, 0): 0, ("KX", 0, 0): -1}, -2, W - (n0 - 1))}
if __name__ == "__main__":
    print("== P on A and B, Q on C"); prove("casc_T3_PPQ.pkl", PPQ)
    print("== Q on A, P on B and C"); prove("casc_T3_QPP.pkl", QPP)
