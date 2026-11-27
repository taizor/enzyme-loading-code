"""Size-free unsafe side for the 10 critical forms of one phosphatase on six tiers.
Target coefficient: from casc_word_mech_T6.pkl (exactly 1 * (W - K_w) at the stated rung kinds/indices, Q6 for R).
Weights: the rule weights of casc_word_jac.py (groups of the target species, weights NG - 2i; all other species -NG).
Check: over the generic support (all nonzero 6-tier universal patterns: chain + non-chain), no monomial other than the
target reaches the target's weight (each species may take the weight of a target slot of its own kind and tier, or 'other').
Usage: casc_T6_unsafe_proof.py"""
import pickle, itertools
T = 6
MECH = pickle.load(open("casc_word_mech_T6.pkl", "rb"))
def groups(word, M):
    lets = word.split(); di = lets.index("d") if "d" in lets else 0; tl = [x for x in lets if x != "d"]; bt = di
    sp_t = {}
    for v in M["target"]:
        if v[0] != "u": sp_t.setdefault(v[1], []).append(v)
    if bt == 0:
        return [[("X", 0, 1)], [("KX", 0, 1)] + sp_t[1]] + [sp_t[t] for t in range(2, T - 1)] + [[("KX", T - 1, 1)], [("PX", T - 1, 1)]]
    Xs = [v for v in sp_t[bt] if v[0] == "X"][0]; G = [[Xs, ("u", "E1")]]
    for t in range(bt + 1, T - 1): G.append(sp_t[t])
    if bt == T - 1: G.append([("PX", T - 1, 1)])
    else: G += [[("KX", T - 1, 1)], [("PX", T - 1, 1)]]
    lead = 0
    while lead + 1 < bt and tl[lead] == "f": lead += 1
    G.append([("PX", 0, 1)] + [v for t in range(1, lead + 1) for v in sp_t[t]])
    for t in range(lead + 1, bt): G.append(sp_t[t])
    return G
supp = set()
for p in ["casc_T6_chain.pkl", "casc_T6_nc/all_F.pkl"]:
    for m, c in pickle.load(open(p, "rb"))["formulas"]: supp.add(tuple(sorted(m, key=str)))
print(f"generic support: {len(supp)} monomials", flush=True)
for word, M in MECH.items():
    G = groups(word, M); NG = len(G)
    spec = {v: NG - 2 * i for i, g in enumerate(G) for v in g}; other = -NG
    assert set(spec) == set(M["target"])
    wT = sum(spec.values()); target = tuple(sorted(M["target"], key=str)); bad = 0
    slots = {}
    for s in spec: slots.setdefault(("u", s[1]) if s[0] == "u" else (s[0], s[1]), []).append(s)
    for m in supp:
        labs = sorted(set(m), key=str); mult = {v: m.count(v) for v in labs}
        best = -10 ** 9
        choices = [[None] + slots.get(("u", v[1]) if v[0] == "u" else (v[0], v[1]), []) for v in labs]
        for ch in itertools.product(*choices):
            used = [s for s in ch if s is not None]
            if len(used) != len(set(used)): continue
            wt = sum(mult[v] * (spec[s] if s is not None else other) for v, s in zip(labs, ch))
            is_t = all(s is not None for s in ch) and sorted(used, key=str) == list(target) and all(mult[v] == 1 for v in labs)
            if wt >= wT and not is_t: bad += 1; break
    print(f"{word:14s} weights {NG - 2 * 0}..{NG - 2 * (NG - 1)}, other {other}; w(target) = {wT}; coefficient = {M['ratio']} * {'Q6' if word == 'R' else '(W - K)'}; competitors with weight >= w(target): {bad}", flush=True)
