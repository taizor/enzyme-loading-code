"""Targeted extraction of the critical coefficients of the reversed-upstream mechanism without the full expansion.
Network: n-site upstream cycle A0..An (kinase E1, phosphatase P), K = An phosphorylates B -> Bp, P dephosphorylates Bp.
Target concentration part:  A0 * K:B * E1:A_j * P:Bp  (one group per j).  Only complements comp (|comp| = #laws)
that can produce it are expanded: comp in {A0} x {K:B, K} x {E1:A_j, E1} x {P:Bp, P}.
For the reversed-upstream flux pattern, every rate monomial's coefficient is collected as a polynomial in W
(enzyme substitution [E] = u_E + W * sum complexes).  Prints the distinct polynomials and their largest real root."""
import sys, itertools, time
from collections import defaultdict
import numpy as np, sympy as sp_
from scipy.linalg import null_space
from enzymatic import build
from gencert import conformal_rays
from poscheck import mono_mul

W = sp_.Symbol("W")


def network(n):
    conv = [("E1", f"A{i}", f"A{i+1}") for i in range(n)] + [("P", f"A{i+1}", f"A{i}") for i in range(n)]
    conv += [(f"A{n}", "B", "Bp"), ("P", "Bp", "B")]
    return conv


def core_terms_for(nu_p, nu_m, comps):
    S = (nu_m - nu_p).astype(int); nsp, R = S.shape; rank = np.linalg.matrix_rank(S)
    Pp = nu_p.T.astype(float); Pm = nu_m.T.astype(float); out = defaultdict(int)
    for comp in comps:
        T = tuple(s for s in range(nsp) if s not in comp)
        ST = S[list(T), :].astype(float)
        if np.linalg.matrix_rank(ST) < rank: continue
        for Rp in itertools.combinations(range(R), rank):
            dS = np.linalg.det(ST[:, list(Rp)])
            if abs(dS) < 0.5: continue
            dS = int(round(dS))
            Fp = Pp[np.ix_(Rp, T)]; Fm = Pm[np.ix_(Rp, T)]
            opts = []; ok = True
            for i in range(rank):
                o = []
                if Fp[i].any(): o.append(("f", Fp[i]))
                if Fm[i].any(): o.append(("b", -Fm[i]))
                if not o: ok = False; break
                opts.append(o)
            if not ok: continue
            for choice in itertools.product(*opts):
                d = np.linalg.det(np.array([c[1] for c in choice]))
                if abs(d) < 0.5: continue
                out[(frozenset((Rp[i], choice[i][0]) for i in range(rank)), tuple(sorted(comp)))] += dS * int(round(d))
    return {k: v for k, v in out.items() if v != 0}, rank


def analyse(n, j):
    conv = network(n); crn, sp = build(conv); ix = {s: i for i, s in enumerate(sp)}
    K = f"A{n}"
    target = sorted(["A0", f"{K}:B", f"E1:A{j}", "P:Bp"])
    comps = [tuple(sorted(ix[c] for c in combo)) for combo in itertools.product(["A0"], [f"{K}:B", K], [f"E1:A{j}", "E1"], ["P:Bp", "P"])]
    t0 = time.time(); terms, rank = core_terms_for(crn.nu_p, crn.nu_m, comps)
    # reversed upstream: all 2n upstream conversions negative, downstream two positive
    sigma = np.array([-1] * (2 * n) + [1, 1])
    subs = sorted({s for _, S, P in conv for s in (S, P)})
    Sc = np.zeros((len(subs), len(conv)))
    for c, (_, S, P) in enumerate(conv): Sc[subs.index(S), c] -= 1; Sc[subs.index(P), c] += 1
    rays = conformal_rays(null_space(Sc), sigma)
    Jalts = {c: [(f"l{k}", abs(r[c])) for k, r in enumerate(rays) if r[c] != 0] for c in range(len(conv))}
    cpl = {E: [s for s in sp if s.startswith(E + ":")] for E in ("E1", "P", K)}
    poly = defaultdict(lambda: sp_.Integer(0))
    for (ch, comp), coeff in terms.items():
        # x-part choices that hit the target exactly, with W power
        opts = []
        for s_ in comp:
            nm = sp[s_]
            opts.append([(nm, 0)] if nm not in cpl else [(c, 1) for c in cpl[nm]])   # u_E excluded (target has none)
        wp = [sum(w for _, w in combo) for combo in itertools.product(*opts) if sorted(v for v, _ in combo) == target]
        if not wp: continue
        wfac = sum(W ** p for p in wp)
        parts = [((), 1)]
        for r, kind in ch:
            c = r // 2; s = sigma[c]
            if (kind == "f") == (s > 0):
                other = f"b{r}" if kind == "f" else f"f{r}"
                alts = [(((other, 1),), 1)] + [(((lv, 1),), sp_.nsimplify(cf)) for lv, cf in Jalts[c]]
            else:
                alts = [((((f"b{r}" if kind == "b" else f"f{r}"), 1),), 1)]
            parts = [(mono_mul(pm, a), pc * ac) for pm, pc in parts for a, ac in alts]
        for pm, pc in parts:
            poly[pm] += coeff * pc * wfac
    sgn = (-1) ** rank
    distinct = defaultdict(int)
    for k_, p in poly.items():
        p = sp_.expand(sgn * p)
        if p != 0: distinct[p] += 1
    best = None
    rows = []
    for p, cnt in distinct.items():
        rr = [float(sp_.re(r)) for r in sp_.Poly(p, W).nroots() if abs(sp_.im(r)) < 1e-12 and sp_.re(r) > 0]
        mx = max(rr) if rr else None
        if mx is not None and (best is None or mx > best[0]): best = (mx, p)
        rows.append((p, cnt, mx))
    print(f"n_up={n}, group E1:A{j}: {len(terms)} restricted core terms, {sum(distinct.values())} rate monomials, "
          f"{len(distinct)} distinct W-polynomials ({time.time()-t0:.0f}s)", flush=True)
    for p, cnt, mx in sorted(rows, key=lambda t: -(t[2] or -1))[:4]:
        print(f"     {cnt:5d} x  {sp_.factor(p)}   largest positive root {mx}", flush=True)
    return best


if __name__ == "__main__":
    n = int(sys.argv[1]); js = [int(v) for v in sys.argv[2].split(",")] if len(sys.argv) > 2 else range(n)
    for j in js: analyse(n, j)
