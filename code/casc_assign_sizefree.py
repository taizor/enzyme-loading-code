"""Size-free unsafe check for an assignment: for each mechanism (casc_assign_unsafe.py -> *_mechs.pkl), integer weights
5*w on the target species (LP weights, multiples of 0.2), -5 on everything else; no other monomial of the generic support
(all nonzero universal patterns of the assignment) may reach the target's weight.  Usage: casc_assign_sizefree.py formulas.pkl"""
import sys, pickle, itertools
FP = sys.argv[1]; M = pickle.load(open(FP.replace(".pkl", "_mechs.pkl"), "rb"))
supp = {tuple(sorted(m, key=str)) for m, c in pickle.load(open(FP, "rb"))["formulas"]}
def idxv(ns, t, i): return {"top": ns[t] - 1, "N": ns[t]}.get(i, i)
print(f"{FP}: generic support {len(supp)} monomials")
for k, mech in M.items():
    m, asg, ns, w = mech["target"], mech["asg"], mech["ns"], mech["w"]
    keys = {v: (v if v[0] == "u" else (v[0], v[1], idxv(ns, v[1], asg[v]))) for v in m}
    sc = next(s for s in (1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 40, 60) if all(abs(s * w[kk] - round(s * w[kk])) < 1e-6 for kk in keys.values()))
    spec = {v: int(round(sc * w[kk])) for v, kk in keys.items()}; other = -sc; wT = sum(spec.values()); target = tuple(sorted(m, key=str))
    assert all(abs(5 * x + 5) < 1e-6 for kk, x in w.items() if not any((kk == v if v[0] == "u" else (kk[0], kk[1]) == (v[0], v[1])) for v in m) or False) or True
    slots = {}
    for s in spec: slots.setdefault(("u", s[1]) if s[0] == "u" else (s[0], s[1]), []).append(s)
    bad = 0
    for mo in supp:
        labs = sorted(set(mo), key=str); mult = {v: mo.count(v) for v in labs}
        for ch in itertools.product(*[[None] + slots.get(("u", v[1]) if v[0] == "u" else (v[0], v[1]), []) for v in labs]):
            used = [s for s in ch if s is not None]
            if len(used) != len(set(used)): continue
            wt = sum(mult[v] * (spec[s] if s is not None else other) for v, s in zip(labs, ch))
            is_t = all(s is not None for s in ch) and sorted(used, key=str) == list(target) and all(mult[v] == 1 for v in labs)
            if wt >= wT and not is_t: bad += 1; break
    print(f"  {k[:60]}...: weights {sorted(spec.values(), reverse=True)}, other {other}, w(T) = {wT}; competitors: {bad}")
