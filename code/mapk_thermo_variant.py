"""A thermodynamically consistent variant of the bistable MAPK switch (Section 5).
With one ATP/ADP/phosphate reservoir every phosphorylation cycle has the same affinity A = sum over its four reactions
of log(k+/k-).  In counterexample_mapk_sharedP.json the first MEK cycle (KK <-> KKp) has A = 14.14, the four others 18.81.
Here the reference state x and every net flux are kept, and the one-way fluxes of one reaction of that cycle (the one with
the largest backward flux, P:KKp -> P + KK) are changed so that its affinity matches; then the rate constants are
written as exact decimals and k- of one reaction in each of the four other cycles is reset so that the five products
prod(k+/k-) are exactly equal as rationals.  The result is the input of mapk_rational_certificate.py.
Usage: mapk_thermo_variant.py in.json out.json"""
import json, math, sys
from fractions import Fraction as F
d = json.load(open(sys.argv[1])); kp, km, cv, x, sp_ = d["kplus"], d["kminus"], d["conversions"], d["x"], d["species"]
idx = {s: i for i, s in enumerate(sp_)}
reac = []
for e, a, b in cv:
    c = f"{e}:{a}"; reac.append(([e, a], [c])); reac.append(([c], [e, b]))
mono = lambda names: math.prod(x[idx[s]] for s in names)
cyc = {}
for i, (e, a, b) in enumerate(cv): cyc.setdefault(frozenset((a, b)), []).append(i)
cycles = list(cyc.values())
aff = lambda v: sum(math.log(kp[q] / km[q]) for i in v for q in (2 * i, 2 * i + 1))
target = max(aff(v) for v in cycles)
for v in cycles:
    gap = target - aff(v)
    if gap < 1e-6: continue
    q = max((q for i in v for q in (2 * i, 2 * i + 1)), key=lambda q: km[q] * mono(reac[q][1]))
    f, b = kp[q] * mono(reac[q][0]), km[q] * mono(reac[q][1]); j = f - b
    r = (f / b) * math.exp(gap); b2 = j / (r - 1); f2 = j + b2
    kp[q] = f2 / mono(reac[q][0]); km[q] = b2 / mono(reac[q][1])
    print(f"cycle {'/'.join(sorted(set(sum(([cv[i][1], cv[i][2]] for i in v), []))))}: affinity {target - gap:.4f} -> {target:.4f}; "
          f"reaction {'+'.join(reac[q][0])} -> {'+'.join(reac[q][1])}, one-way fluxes {f:.4g}/{b:.4g} -> {f2:.4g}/{b2:.4g}")
# exact equality of the five cycle products
KP = [F(repr(v)) for v in kp]; KM = [F(repr(v)) for v in km]
prod = lambda v: math.prod((KP[q] / KM[q] for i in v for q in (2 * i, 2 * i + 1)), start=F(1))
R0 = prod(cycles[0])
for v in cycles[1:]:
    q = 2 * v[0] + 1                       # the catalytic step of the cycle's first conversion
    KM[q] = KM[q] * prod(v) / R0
assert len({prod(v) for v in cycles}) == 1
print(f"five cycle affinities equal exactly: A/RT = log of one rational = {math.log(R0.numerator) - math.log(R0.denominator):.6f}")
d["kplus"] = [str(v.numerator) + "/" + str(v.denominator) if v.denominator != 1 else str(v.numerator) for v in KP]
d["kminus"] = [str(v.numerator) + "/" + str(v.denominator) if v.denominator != 1 else str(v.numerator) for v in KM]
d["note"] = "thermodynamically consistent variant: rate constants are exact rationals (strings), all cycle affinities equal"
json.dump(d, open(sys.argv[2], "w"), indent=0)
