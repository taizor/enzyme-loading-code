"""EXACT certificate at a quadratic-irrational weight W = (alpha + beta*sqrt(d)) / q.
As in gencert3, multiplying by q^k makes every coefficient an element of Z[sqrt(d)]: a complex contributes
p = alpha + beta*sqrt(d), any other factor q.  Coefficients are stored as pairs (A, B) meaning A + B*sqrt(d) and
their signs are decided exactly (compare A^2 with d*B^2).  Coefficients that vanish exactly (A = B = 0) are allowed:
the certificate needs every NONZERO coefficient to have the stable sign.
Usage: python3 gencert4.py NAME alpha beta d q K   with ONLY="sigma;sigma" (env) to restrict patterns."""
import os, sys, time
from collections import defaultdict
from poscheck import mono_mul


def qsign(A, B, d):
    if B == 0: return (A > 0) - (A < 0)
    if A == 0: return (B > 0) - (B < 0)
    if (A > 0) == (B > 0): return 1 if A > 0 else -1
    # opposite signs: sign of A + B sqrt(d) = sign(A) if A^2 > d B^2
    return (1 if A > 0 else -1) if A * A > d * B * B else (1 if B > 0 else -1)


def cert_pattern_quad(conv, sigma, rays, alpha, beta, d, q, terms, rank, species, K=1):
    enz = sorted({E for E, _, _ in conv})
    cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    Jalts = {}
    for c in range(len(conv)):
        lst = []
        for k, r in enumerate(rays):
            v = abs(float(r[c]))
            if v > 1e-12:
                iv = int(round(v)); assert abs(v - iv) < 1e-9
                lst.append((((f"l{k}", 1),), iv))
        Jalts[c] = lst
    kmax = max(len(comp) for (_, comp) in terms)
    # powers p^j q^(kk-j) as pairs, per total length kk (all comps have the same length k)
    def pw(j, kk):
        A, B = 1, 0
        for _ in range(j): A, B = A * alpha + B * beta * d, A * beta + B * alpha
        return A * q ** (kk - j), B * q ** (kk - j)
    PW = {(j, kk): pw(j, kk) for kk in range(kmax + 1) for j in range(kk + 1)}
    sg = -1 if int(rank) % 2 else 1
    nmono = nneg = nzero = 0; negs = []
    for shard in range(K):
        pa = defaultdict(int); pb = defaultdict(int)
        for (ch, comp), coeff in terms.items():
            kk = len(comp)
            xalts = [((), 0)]
            for s_ in comp:
                nm = species[s_]
                alts = ([(((f"u_{nm}", 1),), 0)] + [(((cc, 1),), 1) for cc in cpl[nm]]) if nm in cpl else [(((nm, 1),), 0)]
                xalts = [(mono_mul(xm, a), j + aj) for xm, j in xalts for a, aj in alts]
            if K > 1:
                xalts = [(xm, j) for xm, j in xalts if hash(xm) % K == shard]
                if not xalts: continue
            parts = [((), int(coeff))]
            for r, kind in ch:
                c = r // 2; s = sigma[c]
                if (kind == "f") == (s > 0):
                    other = f"b{r}" if kind == "f" else f"f{r}"
                    alts = [(((other, 1),), 1)] + Jalts[c]
                else:
                    alts = [((((f"b{r}" if kind == "b" else f"f{r}"), 1),), 1)]
                parts = [(mono_mul(pm, a), pc * ac) for pm, pc in parts for a, ac in alts]
            for xm, j in xalts:
                A, B = PW[(j, kk)]
                for pm, pc in parts:
                    key = mono_mul(pm, xm)
                    pa[key] += pc * A
                    if B: pb[key] += pc * B
        for key, A in pa.items():
            B = pb.get(key, 0)
            if A == 0 and B == 0: nzero += 1; continue
            nmono += 1
            if sg * qsign(A, B, d) < 0:
                nneg += 1
                if len(negs) < 20: negs.append((key, A, B))
        del pa, pb
        if K > 1 and os.environ.get('PROG'): print(f'      shard {shard+1}/{K}, wrong so far {nneg}', flush=True)
    return nmono, nneg, nzero, negs


if __name__ == "__main__":
    os.environ.setdefault("PYTHONHASHSEED", "0")
    from gencert import MODULES
    from gencert2 import terms_cached, patterns
    name = sys.argv[1]; alpha, beta, d, q, K = (int(v) for v in sys.argv[2:7])
    conv = MODULES[name]; terms, rank, species = terms_cached(conv, ())
    pats = patterns(conv)
    if os.environ.get('ONLY'):
        want = [tuple(int(v) for v in t.split(',')) for t in os.environ['ONLY'].split(';')]
        pats = [pt for pt in pats if pt[0] in want]
    print(f"{name}: EXACT certificate at W = ({alpha} + {beta} sqrt({d}))/{q} = {(alpha + beta * d ** 0.5) / q:.10f}; {len(pats)} patterns", flush=True)
    for sigma, rays in pats:
        t0 = time.time(); nm, nn, nz, negs = cert_pattern_quad(conv, sigma, rays, alpha, beta, d, q, terms, rank, species, K=K)
        print(f"   sigma {sigma}: {nm} nonzero monomials, {nn} wrong-signed, {nz} exactly zero ({time.time()-t0:.0f}s)", flush=True)
        for key, A, B in negs[:3]: print("      wrong:", A, B, key, flush=True)
