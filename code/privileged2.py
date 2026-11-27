"""Among NON-autocatalytic closed CRNs that DO admit unstable steady states, can a precision-saturating
state (full observation, admissible family incl. rescue) be unstable?
Step 1: adversarial search over (fluxes, concentrations) for any unstable steady state  -> 'unstable-capable'.
Step 2: for unstable-capable networks, adversarial search over fluxes for an unstable saturating state, then
        attempt rescue over the admissible family (other conservation laws / free zero-demand species)."""
import sys, json
import numpy as np
from scipy.optimize import minimize
from crn import CRN, random_crn
from autocore import has_autocatalysis
from deficiency import deficiency
from stability import admissible_param, stabilise, max_re

rng = np.random.default_rng(int(sys.argv[1]))
mode = sys.argv[2]                       # 'noauto' or 'auto'
ncap_target = int(sys.argv[3])


def generic_instability(crn, starts=10):
    k = crn.ker.shape[1]
    def f(p):
        J = crn.ker @ p[:k]; a = np.abs(J) + np.exp(np.clip(p[k:k + crn.R], -8, 8))
        x = np.exp(np.clip(p[k + crn.R:], -10, 10))
        return -max_re(crn, J, a, x)
    best = -np.inf; bp = None
    for s in range(starts):
        r = minimize(f, np.r_[rng.normal(0, 1, k), rng.normal(0, 2, crn.R), rng.normal(0, 2, crn.Sp)],
                     method="Nelder-Mead", options=dict(maxiter=5000, fatol=1e-12, xatol=1e-10))
        if -r.fun > best: best, bp = -r.fun, r.x
    return best


def saturating_instability(crn, starts=10):
    k = crn.ker.shape[1]
    def first(p):
        J = crn.ker @ p[:k]; a = np.abs(J) + np.exp(np.clip(p[k:], -8, 8))
        d = 0.5 * ((crn.nu_p + crn.nu_m) * (J ** 2 / a)[None, :]).sum(1)
        param, nz = admissible_param(crn, d)
        if param is None: return None
        B, nu0 = param; l = B @ nu0
        x = np.ones(crn.Sp); x[nz] = d[nz] / l[nz]
        return J, a, d, param, nz, x
    best_first = -np.inf; best_after = -np.inf
    for s in range(starts):
        f = lambda p: (lambda o: 1.0 if o is None else -max_re(crn, o[0], o[1], o[5]))(first(p))
        r = minimize(f, np.r_[rng.normal(0, 1, k), rng.normal(0, 2, crn.R)], method="Nelder-Mead",
                     options=dict(maxiter=5000, fatol=1e-12, xatol=1e-10))
        if r.fun >= 1.0: continue
        best_first = max(best_first, -r.fun)
        if -r.fun > 1e-6:
            J, a, d, param, nz, x = first(r.x)
            m, xs = stabilise(crn, J, a, d, param, nz, rng, starts=40)
            best_after = max(best_after, m)
    return best_first, best_after


ncap = 0; nforb = 0; nscreen = 0; rows = []
while ncap < ncap_target:
    Sp = int(rng.integers(5, 8)); R = int(rng.integers(Sp + 1, Sp + 4))
    crn = random_crn(rng, Sp, R, open_prob=0.0)
    if crn is None or crn.L.shape[0] < 1 or crn.ker.shape[1] < 1:
        continue
    # a conservation law positive on all species (full-observation saturation always possible)
    from scipy.optimize import linprog
    res = linprog(np.zeros(crn.L.shape[0]), A_ub=-crn.L.T, b_ub=-np.ones(crn.Sp), bounds=[(None, None)] * crn.L.shape[0], method="highs")
    if res.status != 0:
        continue
    if has_autocatalysis(crn.nu_p, crn.nu_m) != (mode == "auto"):
        continue
    if deficiency(crn.nu_p, crn.nu_m) < 1:
        continue
    nscreen += 1
    g = generic_instability(crn)
    if g <= 1e-6:
        continue
    ncap += 1
    sf, sa = saturating_instability(crn)
    forb = sa > 1e-6
    nforb += forb
    rows.append(dict(Sp=crn.Sp, R=crn.R, generic=g, sat_first=sf, sat_after_rescue=sa))
    print(f"[{mode}] screened {nscreen:4d}  unstable-capable #{ncap}: Sp={crn.Sp} R={crn.R} generic growth {g:+.4f} | "
          f"saturating: first choice {sf:+.4f}, after rescue {sa:+.4f}  {'FORBIDDEN' if forb else ''}", flush=True)
print(f"FINAL [{mode}]: screened {nscreen}, unstable-capable {ncap}, forbidden saturation {nforb}")
json.dump(rows, open(f"privileged2_{mode}_{sys.argv[1]}.json", "w"))
