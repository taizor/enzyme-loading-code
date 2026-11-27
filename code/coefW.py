"""Exact coefficient of ONE monomial of the certificate polynomial as a polynomial in the loading weight W
(uniform: [E] = u_E + W * sum of complexes).  Filters core terms on the concentration part first, so it is fast.
Usage as module: coef_poly(name, sigma, monomial) -> sympy polynomial in W (sign: stable orientation)."""
import sys, sympy as sp_
from collections import Counter
from gencert import MODULES, conformal_rays
from gencert2 import terms_cached, patterns
from poscheck import mono_mul

Wsym = sp_.Symbol("W")


def coef_poly(name, sigma, mono):
    conv = MODULES[name]
    terms, rank, species = terms_cached(conv, ())
    rays = dict(patterns(conv))[tuple(sigma)]
    enz = sorted({E for E, _, _ in conv}); cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    tgt = dict(mono)
    is_rate = lambda v: v[0] in "bfl" and v[1:].isdigit()
    x_t = Counter({v: e for v, e in tgt.items() if not is_rate(v)})
    r_t = tuple(sorted((v, e) for v, e in tgt.items() if is_rate(v)))
    Jalts = {c: [(f"l{k}", abs(r[c])) for k, r in enumerate(rays) if r[c] != 0] for c in range(len(conv))}
    total = sp_.Integer(0)
    for (ch, comp), coeff in terms.items():
        # concentration part: each comp species contributes itself, or (enzyme) u_E or one of its complexes (weight W)
        opts = []
        for s_ in comp:
            nm = species[s_]
            opts.append([(f"u_{nm}", 0)] + [(c, 1) for c in cpl[nm]] if nm in cpl else [(nm, 0)])
        # quick necessary check: every non-enzyme species must be in target
        if any(len(o) == 1 and x_t.get(o[0][0], 0) == 0 for o in opts): continue
        xmatch = []   # list of W-powers for matching choices
        def rec(i, cnt, wp):
            if i == len(opts):
                if cnt == x_t: xmatch.append(wp)
                return
            for v, w in opts[i]:
                if cnt.get(v, 0) + 1 > x_t.get(v, 0): continue
                cnt[v] += 1; rec(i + 1, cnt, wp + w); cnt[v] -= 1
                if cnt[v] == 0: del cnt[v]
        rec(0, Counter(), 0)
        if not xmatch: continue
        # rate part
        parts = [((), 1)]
        for r, kind in ch:
            c = r // 2; s = sigma[c]
            if (kind == "f") == (s > 0):
                other = f"b{r}" if kind == "f" else f"f{r}"
                alts = [(((other, 1),), 1)] + [(((lv, 1),), sp_.nsimplify(cf)) for lv, cf in Jalts[c]]
            else:
                alts = [((((f"b{r}" if kind == "b" else f"f{r}"), 1),), 1)]
            parts = [(mono_mul(pm, a), pc * ac) for pm, pc in parts for a, ac in alts]
        rc = sum(pc for pm, pc in parts if pm == r_t)
        if rc == 0: continue
        total += coeff * rc * sum(Wsym ** wp for wp in xmatch)
    return sp_.expand((-1) ** rank * total)


if __name__ == "__main__":
    sig = (-1, -1, -1, -1, 1, 1)
    mono = (('A', 1), ('App:B', 1), ('E1:Ap', 1), ('P:Bp', 1), ('b11', 1), ('b9', 1), ('f0', 1), ('f3', 1), ('f4', 1), ('f6', 1), ('l0', 1), ('l1', 1), ('l2', 1))
    p = coef_poly("sharedPd1", sig, mono)
    print("dual->single critical coefficient:", p, "  roots:", sp_.solve(p, Wsym))
