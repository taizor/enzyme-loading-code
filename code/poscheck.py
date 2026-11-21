"""Certificate check: is the core determinant of a reversible enzymatic network positive whenever every enzyme
is at most half-saturated?  For each sign pattern of the rung fluxes:
  rung sign +: f_r = b_r + m_rung (b_r >= 0 free);  rung sign -: b_r = f_r + m_rung (f_r >= 0 free)
  half-saturation: [E] = sum_{C in E} [C] + u_E  (u_E >= 0)
Expand e_r * prod x as a polynomial in the free nonnegative variables and count negative coefficients.
Zero negative coefficients (+ at least one positive term) => determinant > 0 on the whole region."""
import sys, time, itertools
from collections import defaultdict
import numpy as np
from combdet import core_det_terms
from enzymatic import build


def futile(n):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    rung = list(range(n)) + list(range(n))
    return conv, rung


def mono_mul(m1, m2):
    d = dict(m1)
    for v, e in m2: d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def check(conv, rung_of_conv, cond="loading", signs=None, verbose=True):
    crn, species = build(conv)
    terms, rank = core_det_terms(crn.nu_p, crn.nu_m)
    rung_of_r = []
    for c in rung_of_conv: rung_of_r += [c, c]
    nr = max(rung_of_conv) + 1
    enz = sorted({E for E, _, _ in conv})
    cplx_of = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    results = {}
    for sg in (signs or itertools.product([1, -1], repeat=nr)):
        poly = defaultdict(int)
        for (ch, comp), coeff in terms.items():
            # rate part: product over chosen (r, kind) -> list of (monomial, coeff) alternatives
            parts = [((), coeff)]
            for r, kind in ch:
                s = sg[rung_of_r[r]]; m = f"m{rung_of_r[r]}"
                if kind == "f":
                    alts = [((f"b{r}", 1),), ((m, 1),)] if s > 0 else [((f"f{r}", 1),)]
                else:
                    alts = [((f"b{r}", 1),)] if s > 0 else [((f"f{r}", 1),), ((m, 1),)]
                parts = [(mono_mul(pm, a), pc) for pm, pc in parts for a in alts]
            # species part
            xalts = [()]
            for s_ in comp:
                name = species[s_]
                if cond == "loading" and name in cplx_of:
                    alts = [((f"u_{name}", 1),)] + [((c, 1),) for c in cplx_of[name]] * INVK
                else:
                    alts = [((name, 1),)]
                xalts = [mono_mul(xm, a) for xm in xalts for a in alts]
            for pm, pc in parts:
                for xm in xalts:
                    poly[mono_mul(pm, xm)] += pc
        poly = {k: v for k, v in poly.items() if v != 0}
        sgn_ = (-1) ** rank
        neg = sum(1 for v in poly.values() if sgn_ * v < 0)
        results[sg] = (len(poly), neg)
        if verbose: print(f"  signs {sg}: {len(poly)} monomials, {neg} negative", flush=True)
    return results, len(terms)


INVK = 1
if __name__ == "__main__":
    n = int(sys.argv[1]); cond = sys.argv[2] if len(sys.argv) > 2 else "loading"
    INVK = int(sys.argv[3]) if len(sys.argv) > 3 else 1      # loading <= 1/INVK  via  E = INVK * sum C + u
    t0 = time.time()
    conv, rung = futile(n)
    res, nt = check(conv, rung, cond)
    allpos = all(neg == 0 for _, neg in res.values())
    print(f"{n}-site futile cycle, condition={cond}: core-det terms {nt}; "
          f"{'POSITIVE for every flux-sign pattern' if allpos else 'NOT certified'} ({time.time()-t0:.0f}s)", flush=True)
