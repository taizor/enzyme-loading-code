"""Exact derivation of the threshold constant a from the reaction regimes of an extremal point.
Tangent of the steady-state set at fixed rate constants (z = d log x, dm = rung-flux changes):
   reaction r with flux J_r:  f_r (nu+^T z)_r - b_r (nu-^T z)_r = (rung change of r)
Limits: irreversible (b_r -> 0, f_r -> J_r): J_r (nu+^T z)_r = dm;   equilibrium (f_r ~ b_r >> |J_r|): (nu+ - nu-)^T z = 0.
Reactions whose regime is finite keep symbolic (f, b).  The direction with z_u = 0 (u in the common species of the
two surviving U-terms) gives  a = -z_C / z_P.  Fluxes are left SYMBOLIC to see whether a depends on them."""
import os, sys, itertools, numpy as np, sympy as sp_
NETF, fn, BND = sys.argv[1], sys.argv[2], float(sys.argv[3])
common = sys.argv[4].split(","); Cname, Pname = sys.argv[5], sys.argv[6]
sys.argv = ["hunt2.py", NETF, "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
n = crn.Sp; R = crn.R; ix = {s: i for i, s in enumerate(sp)}
p = np.load(fn)
J = crn.ker @ p[:k]; ratio = np.exp(np.clip(p[k:k + R], -BND, BND))     # a/|J| - 1
regime = ["irr" if ratio[r] < 1e-3 else ("eq" if ratio[r] > 1e3 else "fin") for r in range(R)]
# rung of each reaction: conversions are consecutive pairs; rung = flux-mode coordinate via ker
z = sp_.symbols("z0:%d" % n); Js = sp_.symbols("J0:%d" % R, positive=True)
conv_of = [r // 2 for r in range(R)]
dmc = sp_.symbols("dm0:%d" % (R // 2))        # per-conversion flux change (binding = catalysis at steady state)
eqs = []
for r in range(R):
    nup = crn.nu_p[:, r]; num = crn.nu_m[:, r]; sgn = np.sign(J[r])
    lin_p = sum(int(nup[i]) * z[i] for i in range(n)); lin_m = sum(int(num[i]) * z[i] for i in range(n))
    if regime[r] == "eq": eqs.append(lin_p - lin_m)
    elif regime[r] == "irr":
        eqs.append((Js[r] * lin_p if sgn > 0 else -Js[r] * lin_m) - sgn * dmc[conv_of[r]] * 1)   # forward-dominated
    else:
        fr, br = sp_.symbols(f"f{r} b{r}", positive=True); eqs.append(fr * lin_p - br * lin_m - dmc[conv_of[r]])
# conversion flux changes must form a flux mode: S_conv dm = 0
subs = sorted({s for _, S_, P_ in conv for s in (S_, P_)})
Sc = sp_.zeros(len(subs), len(conv))
for c, (_, S_, P_) in enumerate(conv): Sc[subs.index(S_), c] -= 1; Sc[subs.index(P_), c] += 1
eqs += list(Sc * sp_.Matrix(dmc))
eqs += [z[ix[u]] for u in common] + [z[ix[Pname]] - 1]
sol = sp_.solve(eqs, list(z) + list(dmc), dict=True)
print(f"{NETF}: regimes", {f"r{r}": regime[r] for r in range(R)})
if not sol: print("no solution (inconsistent regime pattern)"); sys.exit()
a = sp_.simplify(-sol[0][z[ix[Cname]]])
print(f"a = -z[{Cname}]/z[{Pname}] with z fixed to 0 on {common}:  a = {a}")
print("numeric with the point's own fluxes:", float(a.subs({Js[r]: abs(J[r]) for r in range(R)})) if a.free_symbols <= set(Js) else "depends on finite-regime rates")

# --- reduce with steady-state identities: every reaction carries the flux of its conversion; finite f = b + J ---
convflux = {}
Kc = None
from scipy.linalg import null_space as _ns
jc = sp_.symbols("j0:%d" % (R // 2), positive=True)
reps = {}
for r in range(R):
    reps[Js[r]] = jc[conv_of[r]]
for r in range(R):
    if regime[r] == "fin":
        fr, br = sp_.symbols(f"f{r} b{r}", positive=True); reps[fr] = br + jc[conv_of[r]]
a2 = sp_.simplify(a.subs(reps))
# conversions on the same rung carry the same flux: impose S_conv-kernel relations numerically from the point
Jc = np.array([J[2 * c] for c in range(R // 2)])
groups = {}
for c in range(R // 2):
    key = round(abs(Jc[c]), 9); groups.setdefault(key, []).append(c)
rep2 = {jc[c]: jc[g[0]] for g in groups.values() for c in g}
a3 = sp_.simplify(a2.subs(rep2))
print("reduced with steady-state flux identities:  a =", a3)
