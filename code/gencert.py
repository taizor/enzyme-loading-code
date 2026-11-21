"""General coefficient certificate for enzymatic modules (symbolic in all rates, every flux-direction pattern).
Generalises poscheck/module_cert:
  * flux parameterisation by conformal extreme rays: for a sign pattern sigma of the conversion fluxes J_c, the cone
    {J in ker S_conv : sigma_c J_c >= 0} = {sum_k lam_k ray_k, lam >= 0}; then for a forward conversion f_r = b_r + J_c
    with J_c = sum_k lam_k |ray_kc| (nonnegative polynomial), backward analogously.  Parallel routes allowed.
  * clamped enzymes (chemostatted: removed as species), per-complex loading weights w_C ([E] = u_E + sum w_C [C]).
Returns the number of wrong-signed monomials over all sign patterns (0 => certified)."""
import itertools, time, sys
from collections import defaultdict
import numpy as np
from scipy.linalg import null_space
from combdet import core_det_terms
from enzymatic import build
from poscheck import mono_mul


def conformal_rays(Kc, sigma, tol=1e-9):
    nc, d = Kc.shape; rays = []
    for Z in itertools.combinations(range(nc), d - 1):
        A = Kc[list(Z), :] if Z else np.zeros((0, d))
        N = null_space(A) if A.shape[0] else np.eye(d)
        if N.shape[1] != 1: continue
        v = Kc @ N[:, 0]
        for s in (1, -1):
            w = s * v
            if np.all(sigma * w >= -tol) and np.abs(w).max() > tol:
                w = np.where(np.abs(w) < tol, 0, w); w = w / np.abs(w[np.abs(w) > 0]).min()
                if not any(np.allclose(w, r) for r in rays): rays.append(w)
    return rays


def cert(conv, clamped=(), weights=None, verbose=False, hook=None):
    weights = weights or {}
    crn, species = build(conv)
    keep = [i for i, s in enumerate(species) if s not in clamped]
    nu_p, nu_m = crn.nu_p[keep], crn.nu_m[keep]; species = [species[i] for i in keep]
    terms, rank = core_det_terms(nu_p, nu_m)
    # conversion-level stoichiometry on substrate forms
    subs = sorted({s for _, S, P in conv for s in (S, P)})
    Sc = np.zeros((len(subs), len(conv)))
    for c, (_, S, P) in enumerate(conv): Sc[subs.index(S), c] -= 1; Sc[subs.index(P), c] += 1
    Kc = null_space(Sc)
    enz = sorted({E for E, _, _ in conv} - set(clamped))
    cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    bad = 0; npat = 0; nmono = 0
    for sigma in itertools.product([1, -1], repeat=len(conv)):
        sigma = np.array(sigma)
        rays = conformal_rays(Kc, sigma)
        if not rays: continue
        # every conversion must be strictly driven in its sign by some ray, else pattern lies on a face (covered)
        if not all(any(r[c] != 0 for r in rays) for c in range(len(conv))): continue
        npat += 1
        Jalts = {c: [((f"l{k}", 1),) for k, r in enumerate(rays) if r[c] != 0] for c in range(len(conv))}
        Jcoef = {c: [abs(r[c]) for r in rays if r[c] != 0] for c in range(len(conv))}
        poly = defaultdict(float)
        for (ch, comp), coeff in terms.items():
            parts = [((), float(coeff))]
            for r, kind in ch:
                c = r // 2; s = sigma[c]
                if (kind == "f") == (s > 0):     # the larger rate: f = b + J (s>0) or b = f + |J| (s<0)
                    other = f"b{r}" if kind == "f" else f"f{r}"
                    alts = [(((other, 1),), 1.0)] + list(zip(Jalts[c], Jcoef[c]))
                else:
                    alts = [((((f"b{r}" if kind == "b" else f"f{r}"), 1),), 1.0)]
                parts = [(mono_mul(pm, a), pc * ac) for pm, pc in parts for a, ac in alts]
            xalts = [((), 1.0)]
            for s_ in comp:
                nm = species[s_]
                alts = ([(((f"u_{nm}", 1),), 1.0)] + [(((cc, 1),), float(weights.get(cc, 1))) for cc in cpl[nm]]) if nm in cpl else [(((nm, 1),), 1.0)]
                xalts = [(mono_mul(xm, a), xc * ac) for xm, xc in xalts for a, ac in alts]
            for pm, pc in parts:
                for xm, xc in xalts: poly[mono_mul(pm, xm)] += pc * xc
        scale = max(abs(v) for v in poly.values())
        poly = {k: v for k, v in poly.items() if abs(v) > 1e-9 * scale}
        nb = sum(1 for v in poly.values() if (-1) ** rank * v < 0)
        if hook is not None and nb: nb = hook(tuple(sigma), poly, rank)
        bad += nb; nmono += len(poly)
        if verbose: print(f"   sigma {tuple(sigma)}: {len(rays)} rays, {len(poly)} monomials, {nb} wrong", flush=True)
    return bad, npat, nmono, len(terms)


MODULES = {
    "1site": [("E", "S0", "S1"), ("F", "S1", "S0")],
    "2site": [("E", "S0", "S1"), ("E", "S1", "S2"), ("F", "S2", "S1"), ("F", "S1", "S0")],
    "3site": [("E", f"S{i}", f"S{i+1}") for i in range(3)] + [("F", f"S{i+1}", f"S{i}") for i in range(3)],
    "sharedP1": [("E1", "A", "Ap"), ("P", "Ap", "A"), ("Ap", "B", "Bp"), ("P", "Bp", "B")],
    "sharedPd": [("E1", "A", "Ap"), ("P", "Ap", "A"), ("Ap", "B", "Bp"), ("Ap", "Bp", "Bpp"), ("P", "Bpp", "Bp"), ("P", "Bp", "B")],
    "sharedPd1": [("E1", "A", "Ap"), ("E1", "Ap", "App"), ("P", "App", "Ap"), ("P", "Ap", "A"), ("App", "B", "Bp"), ("P", "Bp", "B")],
    "sharedPdd": [("E1", "A", "Ap"), ("E1", "Ap", "App"), ("P", "App", "Ap"), ("P", "Ap", "A"), ("App", "B", "Bp"), ("App", "Bp", "Bpp"), ("P", "Bpp", "Bp"), ("P", "Bp", "B")],
    "sharedP31": [("E1", "A0", "A1"), ("E1", "A1", "A2"), ("E1", "A2", "A3"), ("P", "A3", "A2"), ("P", "A2", "A1"), ("P", "A1", "A0"), ("A3", "B", "Bp"), ("P", "Bp", "B")],
    # kinase sharing along a path (Nov 1): K phosphorylates A and also B; B is also phosphorylated by A's top form
    "sharedK11": [("K", "A", "Ap"), ("F1", "Ap", "A"), ("Ap", "B", "Bp"), ("K", "B", "Bp"), ("F2", "Bp", "B")],
    "sharedK12": [("K", "A", "Ap"), ("F1", "Ap", "A"), ("Ap", "B", "Bp"), ("Ap", "Bp", "Bpp"), ("K", "B", "Bp"), ("K", "Bp", "Bpp"), ("F2", "Bpp", "Bp"), ("F2", "Bp", "B")],
    "sharedK21": [("K", "A", "Ap"), ("K", "Ap", "App"), ("F1", "App", "Ap"), ("F1", "Ap", "A"), ("App", "B", "Bp"), ("K", "B", "Bp"), ("F2", "Bp", "B")],
    "conv1": [("Ka", "C", "Cp"), ("Kb", "C", "Cp"), ("P", "Cp", "C")],
    "prime": [("Ka", "C", "Cp"), ("Kb", "Cp", "Cpp"), ("P", "Cpp", "Cp"), ("P", "Cp", "C")],
    "convdual": [("Ka", "C", "Cp"), ("Ka", "Cp", "Cpp"), ("Kb", "C", "Cp"), ("Kb", "Cp", "Cpp"), ("P", "Cpp", "Cp"), ("P", "Cp", "C")],
}

if __name__ == "__main__":
    name = sys.argv[1]; clamped = tuple(c for c in sys.argv[2].split(",") if c) if len(sys.argv) > 2 else ()
    inv = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    conv = MODULES[name]
    w = {f"{E}:{S}": inv for E, S, _ in conv}
    t0 = time.time(); bad, npat, nm, nt = cert(conv, clamped, w)
    print(f"{name} clamped={list(clamped)} loading<=1/{inv:g}: {npat} flux-sign patterns, {nm} monomials, core terms {nt}: "
          f"{'CERTIFIED' if bad == 0 else f'{bad} wrong-signed'} ({time.time()-t0:.0f}s)", flush=True)
