"""EXACT unsafe-side certificates via the leading face of the certificate polynomial along a monomial curve.

The certificate polynomial P (gencert3 variables: concentrations x, free-enzyme excesses u_E, the smaller rate of
every reaction (b_r for forward conversions, f_r for reversed ones) and flux-ray weights l_k) equals
(-1)^r e_r * prod(x) at EVERY positive assignment, and every positive assignment is a genuine steady state with
loading < 1/W ([E]_free = u_E + W * sum complexes).  Along the curve
      v = c_v * t^{w_v}      (t -> infinity)
P(t) = L(W) * t^S + lower order, where S = max score and L(W) = sum over contributions of top score of
coefficient * W^j * prod c_v^{e_v}.  If L(W) < 0 then P < 0 for large t: a wrong-sign steady state with
loading < 1/W EXISTS (exact statement, no floating point).  L is computed as an exact polynomial in W by streaming
over the expansion (no monomial table is stored), for every W at once.

Directions are taken from the explicit families (family_check.py forward, rev_family.py reversed):
  w(x), w(u_E), w(smaller rate of reaction) = exponent pattern in units of s; c = 1 for x and u, 1/2 for rates
  (smaller rate = |J| * ratio / 2), l_k = 1.  Exponents are given in hundredths (integers)."""
import os, sys, time
from fractions import Fraction
from collections import defaultdict
import sympy as sp_
from gencert2 import terms_cached, patterns


def face_poly(conv, sigma, rays, terms, rank, species, wx, wrate, levels=3):
    """wx: dict species-or-'u_E' -> int exponent; wrate: dict reaction index -> int exponent (smaller rate).
    Returns {score: {j: integer coefficient of W^j}} for the top `levels` scores (coefficients scaled by 2^rank)."""
    enz = sorted({E for E, _, _ in conv})
    cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    Jalts = {}
    for c in range(len(conv)):
        lst = []
        for k, r in enumerate(rays):
            v = abs(float(r[c]))
            if v > 1e-12:
                iv = int(round(v)); assert abs(v - iv) < 1e-9
                lst.append(iv)
        Jalts[c] = lst
    top = {}                       # score -> defaultdict(int) over W-power j
    floor = None
    for (ch, comp), coeff in terms.items():
        # concentration part: list of (score, j) with multiplicity
        xa = [(0, 0, 1)]           # (score, W power, multiplicity)
        for s_ in comp:
            nm = species[s_]
            if nm in cpl:
                alts = [(wx[f"u_{nm}"], 0)] + [(wx[cc], 1) for cc in cpl[nm]]
            else:
                alts = [(wx[nm], 0)]
            nx = defaultdict(int)
            for sc, j, m in xa:
                for asc, aj in alts: nx[(sc + asc, j + aj)] += m
            xa = [(sc, j, m) for (sc, j), m in nx.items()]
        # rate part: (score, number of smaller-rate factors, coefficient)
        ra = defaultdict(int); ra[(0, 0)] = int(coeff)
        for r, kind in ch:
            c = r // 2; s = sigma[c]
            nr = defaultdict(int)
            if (kind == "f") == (s > 0):      # larger rate = smaller rate + J (sum of rays)
                for (sc, nb), v in ra.items():
                    nr[(sc + wrate[r], nb + 1)] += v
                    for iv in Jalts[c]: nr[(sc, nb)] += v * iv
            else:
                for (sc, nb), v in ra.items(): nr[(sc + wrate[r], nb + 1)] += v
            ra = nr
        for (rsc, nb), rv in ra.items():
            if rv == 0: continue
            fac = rv * 2 ** (rank - nb)        # smaller rate = (1/2) t^w  -> scale by 2^rank
            for xsc, j, m in xa:
                sc = rsc + xsc
                if floor is not None and sc < floor: continue
                d = top.get(sc)
                if d is None:
                    d = top[sc] = defaultdict(int)
                    if len(top) > levels:
                        del top[min(top)]; floor = min(top)
                d[j] += fac * m
    return {sc: {j: v for j, v in d.items() if v} for sc, d in sorted(top.items(), reverse=True)}


def as_poly(d, sg):
    W = sp_.Symbol("W")
    return sp_.factor(sg * sum(v * W ** j for j, v in d.items()))
