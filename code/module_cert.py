"""Module certificates for the cascade composition theorem.
A module = an n-site cycle (kinase E, phosphatase F).  Two input modes:
  standalone : E conserved (E + its complexes), loading condition on E and F       (this is Theorem 12)
  clamped    : E held fixed (chemostat) -> E removed as a species; only F carries a loading condition
Same polynomial expansion as poscheck.check (symbolic in all rates, every flux-sign pattern), species part with
[F] = u_F + sum_C [C]; the output species S_n stays a free variable (needed: its weight t enters linearly)."""
import sys, time, itertools
from collections import defaultdict
import numpy as np
from combdet import core_det_terms
from enzymatic import build
from poscheck import mono_mul


def cert(n, mode, invk=1, verbose=True):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    rung_of_conv = list(range(n)) + list(range(n))
    crn, species = build(conv)
    nu_p, nu_m = crn.nu_p, crn.nu_m
    if mode == "clamped":
        keep = [i for i, s in enumerate(species) if s != "E"]
        nu_p, nu_m = nu_p[keep], nu_m[keep]; species = [species[i] for i in keep]
    enz = ["F"] if mode == "clamped" else ["E", "F"]
    terms, rank = core_det_terms(nu_p, nu_m)
    rung_of_r = []
    for c in rung_of_conv: rung_of_r += [c, c]
    cplx_of = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    out = {}
    for sg in itertools.product([1, -1], repeat=n):
        poly = defaultdict(int)
        for (ch, comp), coeff in terms.items():
            parts = [((), coeff)]
            for r, kind in ch:
                s = sg[rung_of_r[r]]; m = f"m{rung_of_r[r]}"
                if kind == "f": alts = [((f"b{r}", 1),), ((m, 1),)] if s > 0 else [((f"f{r}", 1),)]
                else: alts = [((f"b{r}", 1),)] if s > 0 else [((f"f{r}", 1),), ((m, 1),)]
                parts = [(mono_mul(pm, a), pc) for pm, pc in parts for a in alts]
            xalts = [()]
            for s_ in comp:
                name = species[s_]
                alts = ([((f"u_{name}", 1),)] + [((c, 1),) for c in cplx_of[name]] * invk) if name in cplx_of else [((name, 1),)]
                xalts = [mono_mul(xm, a) for xm in xalts for a in alts]
            for pm, pc in parts:
                for xm in xalts: poly[mono_mul(pm, xm)] += pc
        poly = {k_: v for k_, v in poly.items() if v != 0}
        sgn = (-1) ** rank
        neg = sum(1 for v in poly.values() if sgn * v < 0)
        # split by the output variable S_n (weight t): t^0 part (S_n absent) and t^1 part (S_n present)
        withS = sum(1 for k_ in poly if any(v == f"S{n}" for v, _ in k_))
        out[sg] = (len(poly), neg, len(poly) - withS, withS)
        if verbose: print(f"  {mode} n={n} signs {sg}: {len(poly)} monomials ({len(poly)-withS} w/o S{n}, {withS} with), {neg} wrong-signed", flush=True)
    return out, len(terms), rank


if __name__ == "__main__":
    n = int(sys.argv[1]); mode = sys.argv[2]; invk = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    t0 = time.time()
    res, nt, rank = cert(n, mode, invk)
    ok = all(v[1] == 0 for v in res.values())
    print(f"{n}-site {mode}, loading <= 1/{invk}: rank {rank}, core terms {nt}: "
          f"{'CERTIFIED (every flux-sign pattern)' if ok else 'NOT certified'} ({time.time()-t0:.0f}s)")
