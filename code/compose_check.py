"""Composition (Schur) lemma for enzymatic cascades, checked on the 3-tier MAPK cascade.

Steady-state map Phi(x) = (independent species equations, conservation laws).  G = D Phi = [[S_hat M]; [L]].
Eliminate the downstream module D (all species whose equations involve only D and the upstream output enzyme y)
quasi-statically:
   det G_full = det G_D^clamp * det G_up(t*),     t* = det G_D^stand / det G_D^clamp  (= d[y]_tot / d[y])
where G_up(t) is the upstream Phi-Jacobian with y's coefficient in its own conservation law replaced by t.
Since det G_up(t) = P0 + t P1 (linear in one matrix entry):
   det G_full = det G_D^clamp * P0 + det G_D^stand * P1.
Applying the lemma again to G_up(t) (module 2 with output weight t) splits the 3-tier determinant into
4 products of module determinants.  This script checks both levels and the sign bookkeeping."""
import numpy as np
from famlaws import build_ext, family_laws
from hunt2_nets import MAPK

crn, sp = build_ext(MAPK)
L, _, _ = family_laws(crn)
ix = {s: i for i, s in enumerate(sp)}
n = crn.Sp; r = np.linalg.matrix_rank(crn.S)


def law_of(s):
    rows = [i for i in range(L.shape[0]) if L[i, ix[s]] > 0.5]
    assert len(rows) == 1; return rows[0]


T1 = ["KKK", "KKKp", "E1", "E2", "E1:KKK", "E2:KKKp"]
T2 = ["KK", "KKp", "KKpp", "KKKp:KK", "KKKp:KKp", "P2", "P2:KKpp", "P2:KKp"]
T3 = ["K", "Kp", "Kpp", "KKpp:K", "KKpp:Kp", "P3", "P3:Kpp", "P3:Kp"]
assert sorted(T1 + T2 + T3) == sorted(sp)
PIV = {"E1": "E1", "E2": "E2", "KKK": "KKK", "P2": "P2", "KK": "KK", "P3": "P3", "K": "K"}   # law -> dropped row
laws = {name: L[law_of(name)] for name in PIV}
tier_laws = {1: ["E1", "E2", "KKK"], 2: ["P2", "KK"], 3: ["P3", "K"]}
out_enzyme = {1: "KKKp", 2: "KKpp"}            # output of tier i = input enzyme of tier i+1
out_law = {1: "KKK", 2: "KK"}                  # the law containing that output species


def jac(f, b, x):
    N = crn.S @ (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T)
    M = N / x[None, :]
    # row operations (unit determinant): y-row += rows of its complexes => y-row has no downstream terms
    M = M.copy()
    for y in ("KKKp", "KKpp"):
        for c in [s for s in sp if s.startswith(y + ":")]: M[ix[y]] += M[ix[c]]
    return M


def G_block(M, tiers, weights):
    """Phi-Jacobian of the subsystem made of the given tiers (columns = their species, rows = their equations
    minus law pivots, then their laws restricted to these columns).  weights: {law: (species, t)} overrides."""
    cols = [s for t in tiers for s in (T1, T2, T3)[t - 1]]
    lawn = [l for t in tiers for l in tier_laws[t]]
    rows = [s for s in cols if s not in [PIV[l] for l in lawn]]
    Gm = [M[ix[s], [ix[c] for c in cols]] for s in rows]
    for l in lawn:
        v = laws[l][[ix[c] for c in cols]].copy()
        if l in weights: v[cols.index(weights[l][0])] = weights[l][1]
        Gm.append(v)
    return np.array(Gm), cols


def G_stand(M, tier, weights):
    """Module `tier` standalone: its species + input enzyme y (conserved: y + its complexes in this module)."""
    y = out_enzyme[tier - 1]
    cols = (T1, T2, T3)[tier - 1] + [y]
    lawn = tier_laws[tier]
    rows = [s for s in cols[:-1] if s not in [PIV[l] for l in lawn]]
    Gm = [M[ix[s], [ix[c] for c in cols]] for s in rows]
    for l in lawn:
        v = laws[l][[ix[c] for c in cols]].copy()
        if l in weights: v[cols.index(weights[l][0])] = weights[l][1]
        Gm.append(v)
    Gm.append(np.array([1.0 if (c == y or c.startswith(y + ":")) else 0.0 for c in cols]))
    return np.array(Gm)


def er(f, b, x):
    N = crn.S @ (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T); M = N / x[None, :]
    from scipy.linalg import null_space
    V = null_space(L)                      # orthonormal basis of ker L
    return np.linalg.det(V.T @ M @ V)


rng = np.random.default_rng(0)
k = crn.ker.shape[1]
worst1 = worst2 = 0.0; signs = set()
for trial in range(400):
    J = crn.ker @ (rng.normal(0, 1, k) * np.exp(rng.normal(0, 1, k)))
    a = np.abs(J) * (1 + np.exp(rng.normal(0, 1.5, crn.R)))
    f, b = (a + J) / 2, (a - J) / 2
    x = np.exp(rng.normal(0, 1.5, n))
    M = jac(f, b, x)
    G3, _ = G_block(M, [1, 2, 3], {})
    d3 = np.linalg.det(G3)
    # level 1: eliminate tier 3
    Gc3, _ = G_block(M, [3], {}); Gs3 = G_stand(M, 3, {})
    dc3, ds3 = np.linalg.det(Gc3), np.linalg.det(Gs3)
    G12 = lambda t: np.linalg.det(G_block(M, [1, 2], {"KK": ("KKpp", t)})[0])
    P0, P1 = G12(0.0), G12(1.0) - G12(0.0)
    lhs1 = dc3 * P0 + ds3 * P1
    worst1 = max(worst1, abs(d3 - lhs1) / (abs(dc3 * P0) + abs(ds3 * P1)))
    # level 2: eliminate tier 2 (with output weight t) from G12(t)
    tot = 0.0; terms = []
    for s3, w3, t in ((0, dc3, 0.0), (1, ds3, None)):
        def g2(tt): return np.linalg.det(G_block(M, [1, 2], {"KK": ("KKpp", tt)})[0])
        Pt = G12(0.0) if s3 == 0 else G12(1.0) - G12(0.0)
        # module-2 determinants with KKpp weight: clamped / standalone as linear functions of t
        def lin(F): return (F(0.0), F(1.0) - F(0.0))
        c2 = lin(lambda tt: np.linalg.det(G_block(M, [2], {"KK": ("KKpp", tt)})[0]))[s3]
        st2 = lin(lambda tt: np.linalg.det(G_stand(M, 2, {"KK": ("KKpp", tt)})))[s3]
        G1 = lambda tt: np.linalg.det(G_block(M, [1], {"KKK": ("KKKp", tt)})[0])
        Q0, Q1 = G1(0.0), G1(1.0) - G1(0.0)
        Pt_comp = c2 * Q0 + st2 * Q1
        worst2 = max(worst2, abs(Pt - Pt_comp) / (abs(c2 * Q0) + abs(st2 * Q1) + 1e-300))
        terms += [w3 * c2 * Q0, w3 * st2 * Q1]
    e = er(f, b, x)
    signs.add((int(np.sign(d3) * np.sign(e) * (-1) ** r),))
print(f"level-1 identity det G3 = Dc3*P0 + Ds3*P1 : max relative error {worst1:.1e}")
print(f"level-2 identity P_s = Dc2_s*Q0 + Ds2_s*Q1 : max relative error {worst2:.1e}")
print(f"sign(det G3) * sign((-1)^r e_r) over samples: {signs}  (constant => det G3 carries the stability sign)")
