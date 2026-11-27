import sys, math
from casc_newton import support, newton
from casc_hull import load
case = sys.argv[1]; up, dn, lone = {"PPQ": (0, 1, 2), "QPP": (1, 2, 0)}[case]
d, T, F, sig = load(f"casc_T3_{case}.pkl")
VS = {"f": (1, 0, -1), "f0": (1, 0, 0), "r": (-1, -1, -2), "r0": (-1, 0, -2)}
for spec in sys.argv[2:]:
    ns = [int(v) for v in spec.split(",")]; N, M, L = ns[up], ns[dn], ns[lone]
    a = M * (N + 2) - 1; B = (N - 1) * (M + 2); C = (2 * N - 1) * (M + 1); Wrr = (B + math.sqrt(B * B + 4 * C)) / 2
    for mech, Wv, pu, pd in (("a", a, [VS["f"]] * N, [VS["f0"]] * M), ("rr", Wrr, [VS["r"]] * N, [VS["r0"]] + [VS["r"]] * (M - 1)),
                             ("lone", L - 1, [VS["f"]] * N, [VS["f0"]] * M)):
        if Wv <= 0: continue
        tiers = {up: pu, dn: pd, lone: [VS["f"]] * L}; cb = [v for t in range(3) for v in tiers[t]]
        sup = support(ns, F, cb, Wv * (1 - 1e-4), T)
        negs = sorted([(v, mo) for mo, v in sup.items() if v < 0])
        for v, mo in negs[:30]:
            dlt, w = newton(sup, mo)
            if dlt > 1e-7:
                print(f"{case} {ns} {mech}: target {mo} coef {v:+.3g} margin {dlt:.3f}; w != -1:", {k: round(x, 3) for k, x in w.items() if abs(x + 1) > 1e-6}); break
        else: print(f"{case} {ns} {mech}: no vertex among {len(negs)} negatives")
