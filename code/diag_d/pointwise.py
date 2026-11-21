# pointwise test of the box-cone condition for every generator, with the conjectured sided box (delta = DSCALE * Pi_{0..j}/(W+1)):
# per block, lead >= sum over the two other coordinates of (g_i >= 0 ? -lo_i : hi_i) |g_i|.  Reports failures by kind and core flag.
import sys, os, collections
_a = sys.argv[:]
os.environ.update(BOX="0", COREKINDS="abcDT")
src = open("ksp_corecone.py").read().split("nz = np.abs(Gm).max(1) > 0")[0]
sys.argv = _a; exec(src)
Xv = ns[0] + 1
for t in range(1, j + 1): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
Pj = int(np.prod([v + 1 for v in ns[:j + 1]])); dl = float(os.environ.get("DSCALE", "2")) * Pj / (Wv + 1)
if os.environ.get('CLOSEDBOX'):   # Lemma 117 signed, closed form: d = 2(n_j+1)X_{j-1}/(W+1), dP = 4(n_j+1)X_{j-1}/(W+1)
    Xp = ns[0] + 1
    for t in range(1, j): Xp = (ns[t] + 1) * Xp + (ns[t] if t % 2 else 0)
    dl = 2 * (ns[j] + 1) * Xp / (Wv + 1)
dP = 2 * dl if os.environ.get('CLOSEDBOX') else dl
big, sml = Xv * (1 + dl), (Xv - (1 if j % 2 == 1 else 0)) * (1 + dl)
R = {2: (-big, sml), 1: (-sml / (Wv + 1), big / (Wv + 1)), 3: (-sml / (Wv + 1), big / (Wv + 1)), 5: (-sml, big),
     6: (-dP / (Wv + 1), (1 + dP) / (Wv + 1)), 7: (-(1 + dP) / (Wv + 1), dP / (Wv + 1))}
BLK = {0: (1, 2), 4: (3, 5), 8: (6, 7)}
st = collections.Counter(); worst = {}
for i, g in enumerate(Gm):
    if np.abs(g).max() == 0: continue
    ok = True; marg = 9
    for lead, cs in BLK.items():
        need = sum((-R[c][0] if g[c] >= 0 else R[c][1]) * abs(g[c]) for c in cs)
        if need == 0 and g[lead] >= 0: continue
        m = (g[lead] - need) / max(need, 1e-300)
        marg = min(marg, m)
        if g[lead] < need * (1 - 1e-12): ok = False
    lb = lab[i]; key = ((lb if lb == 'a' else lb[0]), bool(core[i]), ok); st[key] += 1
    k2 = ((lb if lb == 'a' else lb[0]), bool(core[i])); worst[k2] = min(worst.get(k2, 9), marg)
print(f"n = {ns}, j = {j}: (kind, core, pointwise ok) -> {dict(st)}")
print("   min relative margin (lead - need)/need by (kind, core):", {k: round(v, 4) for k, v in worst.items()})
