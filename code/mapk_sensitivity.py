"""Numerical sensitivity of the bistable MAPK switch (Section 5) to the rate constants; floating point, not a proof.
Every rate constant is multiplied by an independent factor drawn uniformly from [1 - d, 1 + d]; the totals are kept.
From the three certified states (Off, saddle, On) Newton's method finds the steady states of the perturbed model on the
same stoichiometric class (Off and On by following the flow from the certified states). A sample keeps the switch if it has three distinct positive steady states, Off and On have
every eigenvalue on the class with negative real part, the saddle has exactly one with positive real part, and every
loading at the saddle is below 1.  With the fourth argument "affinity", the perturbed rate constants are then corrected
so that every phosphorylation cycle keeps its affinity (the product of k+/k- over its four reactions): k- of the
catalytic step of the cycle's first conversion absorbs the change.
Usage: mapk_sensitivity.py data.json [samples] [seed] [affinity]"""
import json, sys, numpy as np
from scipy.optimize import root
from scipy.integrate import solve_ivp
KEEP = len(sys.argv) > 4 and sys.argv[4] == "affinity"
p = sys.argv[1]; NS = int(sys.argv[2]) if len(sys.argv) > 2 else 200; rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
d = json.load(open(p)); names = d["species"]; N = len(names); idx = {v: i for i, v in enumerate(names)}
x0 = np.array([float(eval(str(v))) for v in d["x"]]); kp0 = np.array([float(eval(str(v))) for v in d["kplus"]]); km0 = np.array([float(eval(str(v))) for v in d["kminus"]])
pairs = []; cols = []
for e, a, b in d["conversions"]:
    c = f"{e}:{a}"
    for ra, pa in [([e, a], [c]), ([c], [e, b])]:
        ra = [idx[s] for s in ra]; pa = [idx[s] for s in pa]; pairs.append((ra, pa))
        cols.append([pa.count(i) - ra.count(i) for i in range(N)])
S = np.array(cols, float).T
U, sv, _ = np.linalg.svd(S); r = int((sv > 1e-9).sum()); B = U[:, :r]           # orthonormal basis of im S
def vel(x, kp, km): return np.array([kp[q] * np.prod(x[ra]) - km[q] * np.prod(x[pa]) for q, (ra, pa) in enumerate(pairs)])
def jacx(x, kp, km):
    G = np.zeros((len(pairs), N))
    for q, (ra, pa) in enumerate(pairs):
        for inds, k in [(ra, kp[q]), (pa, -km[q])]:
            for j, i in enumerate(inds): G[q, i] += k * np.prod(x[inds[:j] + inds[j + 1:]])
    return S @ G
X = lambda z: x0 + B @ z
f = lambda z, kp, km: B.T @ (S @ vel(X(z), kp, km))
jz = lambda z, kp, km: B.T @ jacx(X(z), kp, km) @ B
def states(kp, km):
    z0 = np.zeros(r); jj = jz(z0, kp, km); ev, V = np.linalg.eig(jj); v = V[:, np.argmax(ev.real)].real
    out = [z0]
    for sg in (-1, 1):
        sol = solve_ivp(lambda t, z: f(z, kp, km), (0, 400), z0 + sg * 1e-3 * v, method="BDF", jac=lambda t, z: jz(z, kp, km), rtol=1e-9, atol=1e-12)
        out.append(sol.y[:, -1])
    return out
cyc = {}
for i, (e, a, b) in enumerate(d["conversions"]): cyc.setdefault(frozenset((a, b)), []).append(i)
cycles = list(cyc.values())
def keep_affinity(kp, km):
    for v in cycles:
        q = 2 * v[0] + 1
        r0 = np.prod([kp0[t] / km0[t] for i in v for t in (2 * i, 2 * i + 1)]); r = np.prod([kp[t] / km[t] for i in v for t in (2 * i, 2 * i + 1)])
        km[q] *= r / r0
    return km
REF = states(kp0, km0)                       # saddle, Off, On of the unperturbed model
enz = sorted({e for e, a, b in d["conversions"]})
def loads(x): return {e: sum(x[idx[c]] for c in names if c.startswith(e + ":")) / x[idx[e]] for e in enz}
print(f"reference: rank {r}; saddle loadings " + ", ".join(f"{e} {v:.3f}" for e, v in loads(X(REF[0])).items()))
for dlt in (0.05, 0.10, 0.20):
    keep = 0; fails = {}
    for _ in range(NS):
        kp = kp0 * rng.uniform(1 - dlt, 1 + dlt, kp0.size); km = km0 * rng.uniform(1 - dlt, 1 + dlt, km0.size)
        if KEEP: km = keep_affinity(kp, km)
        zs = []
        for i, z in enumerate(REF):
            if i:                            # Off and On: follow the flow from the reference state, then polish
                z = solve_ivp(lambda t, w: f(w, kp, km), (0, 2000), z, method="BDF", jac=lambda t, w: jz(w, kp, km), rtol=1e-9, atol=1e-12).y[:, -1]
                starts = [z]
            else:                            # saddle: Newton from the reference saddle and from points towards Off and On
                starts = [z] + [z + t * (REF[k] - z) for k in (1, 2) for t in (0.1, 0.3)]
            got = None
            for z1 in starts:
                sol = root(f, z1, args=(kp, km), jac=jz, tol=1e-12)
                if sol.success and np.max(abs(f(sol.x, kp, km))) < 1e-9 and (X(sol.x) > 0).all():
                    got = sol.x; break
            zs.append(got)
        why = None
        if any(z is None for z in zs): why = "a state not found"
        else:
            xs = [X(z) for z in zs]
            if min(x.min() for x in xs) <= 0: why = "not positive"
            elif min(np.linalg.norm(xs[i] - xs[j]) for i in range(3) for j in range(i)) < 1e-6: why = "states merged"
            else:
                npos = [int((np.linalg.eigvals(jz(z, kp, km)).real > 0).sum()) for z in zs]
                if npos != [1, 0, 0]: why = f"inertia {npos}"
                elif max(loads(xs[0]).values()) >= 1: why = "saddle loading >= 1"
        if why is None: keep += 1
        else: fails[why] = fails.get(why, 0) + 1
    print(f"{'affinities kept, ' if KEEP else ''}rate constants perturbed by up to {dlt:.0%}: switch kept in {keep} of {NS} samples; lost: {fails or 'none'}", flush=True)
