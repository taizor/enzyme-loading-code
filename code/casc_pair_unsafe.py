"""Unsafe-side spot checks for PPQ / QPP: Newton test just below and above W_c = max(a, W_rr, n_lone - 1) at candidate vertex
combinations (pair forward / pair doubly reversed, lone tier forward or backward variants)."""
import sys, math, itertools
from casc_newton import unsafe_at
case = sys.argv[1]; up, dn, lone = {"PPQ": (0, 1, 2), "QPP": (1, 2, 0)}[case]
VS = {"f": (1, 0, -1), "f0": (1, 0, 0), "f1": (1, 1, -1), "r": (-1, -1, -2), "r0": (-1, 0, -2), "rb": (-1, 0, -1)}
for spec in sys.argv[2:]:
    ns = [int(v) for v in spec.split(",")]; N, M, L = ns[up], ns[dn], ns[lone]
    a = M * (N + 2) - 1; B = (N - 1) * (M + 2); C = (2 * N - 1) * (M + 1); Wrr = (B + math.sqrt(B * B + 4 * C)) / 2
    Wc = max(a, Wrr, L - 1); which = max((("a", a), ("W_rr", Wrr), ("lone", L - 1)), key=lambda kv: kv[1])[0]
    cands = []
    pair_opts = {"fwd": ([VS["f"]] * N, [VS["f0"]] * M), "rr": ([VS["r"]] * N, [VS["r0"]] + [VS["r"]] * (M - 1))}
    lone_opts = {"f": [VS["f"]] * L, "f0": [VS["f0"]] * L, "f1": [VS["f1"]] * L, "rb": [VS["rb"]] * L}
    for pk, (pu, pd) in pair_opts.items():
        for lk, lv in lone_opts.items():
            tiers = {up: pu, dn: pd, lone: lv}; cands.append((pk + "/" + lk, [v for t in range(3) for v in tiers[t]]))
    below = above = None
    for name, cb in cands:
        _, nneg, best = unsafe_at(f"casc_T3_{case}.pkl", ns, cb, Wc * (1 - 1e-4))
        if best and below is None: below = name
        _, nneg2, best2 = unsafe_at(f"casc_T3_{case}.pkl", ns, cb, Wc * (1 + 1e-4))
        if best2: above = name
    print(f"{case} {ns}: W_c = {Wc:.4f} ({which}); negative Newton vertex just below at {below}; just above: {above}")
