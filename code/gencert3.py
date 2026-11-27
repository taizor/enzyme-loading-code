"""EXACT (integer) version of gencert2.cert_pattern.
Uniform rational weight W = p/q: [E]_free = u_E + (p/q) * sum complexes.  Every concentration part has exactly
k factors (one per conservation-law complement species), so multiplying the polynomial by q^k makes every
coefficient an integer: a complex contributes p, any other factor (u_E or a non-enzyme species) contributes q.
Flux rays of these networks are 0/1 vectors (checked, then rounded).  All arithmetic is in Python ints: the sign
test is exact (no tolerance).  Same sharding on the concentration part as gencert2.
Usage: python3 gencert3.py NAME p q K i0 i1 "done-sigmas"   (logs one line per pattern)"""
import os, sys, time
from collections import defaultdict
from poscheck import mono_mul


def cert_pattern_exact(conv, sigma, rays, p, q, terms, rank, species, K=1, keep_neg=200):
    enz = sorted({E for E, _, _ in conv})
    cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    Jalts = {}
    for c in range(len(conv)):
        lst = []
        for k, r in enumerate(rays):
            v = abs(float(r[c]))
            if v > 1e-12:
                iv = int(round(v)); assert abs(v - iv) < 1e-9, "non-integral flux ray"
                lst.append((((f"l{k}", 1),), iv))
        Jalts[c] = lst
    sg = -1 if int(rank) % 2 else 1; nmono = 0; negs = []; nneg = 0; maxabs = 0
    for shard in range(K):
        poly = defaultdict(int)
        for (ch, comp), coeff in terms.items():
            xalts = [((), 1)]
            for s_ in comp:
                nm = species[s_]
                alts = ([(((f"u_{nm}", 1),), q)] + [(((cc, 1),), p) for cc in cpl[nm]]) if nm in cpl else [(((nm, 1),), q)]
                xalts = [(mono_mul(xm, a), xc * ac) for xm, xc in xalts for a, ac in alts]
            if K > 1:
                xalts = [(xm, xc) for xm, xc in xalts if hash(xm) % K == shard]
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
            for xm, xc in xalts:
                for pm, pc in parts:
                    poly[mono_mul(pm, xm)] += pc * xc
        for k_, v in poly.items():
            if v == 0: continue
            nmono += 1
            if abs(v) > maxabs: maxabs = abs(v)
            if sg * v < 0:
                nneg += 1
                if len(negs) < keep_neg: negs.append((k_, sg * v))
        del poly
        if K > 1 and os.environ.get('PROG'): print(f'      shard {shard+1}/{K} done, wrong so far {nneg}', flush=True)
    return nmono, nneg, negs, maxabs


if __name__ == "__main__":
    os.environ.setdefault("PYTHONHASHSEED", "0")
    from gencert import MODULES
    from gencert2 import terms_cached, patterns
    name, p, q, K, i0, i1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    done = {tuple(int(v) for v in s.split(",")) for s in sys.argv[7].split(";")} if len(sys.argv) > 7 and sys.argv[7] else set()
    conv = MODULES[name]
    terms, rank, species = terms_cached(conv, ())
    pats = [pt for pt in patterns(conv) if pt[0] not in done]
    if os.environ.get('ONLY'):
        want = [tuple(int(v) for v in t.split(',')) for t in os.environ['ONLY'].split(';')]
        pats = [pt for pt in pats if pt[0] in want]
    print(f"{name}: EXACT certificate at W = {p}/{q} = {p/q:.8f}; {len(pats)} patterns; running {i0}..{i1 - 1}", flush=True)
    for sigma, rays in pats[i0:i1]:
        t0 = time.time(); nm, nn, negs, mx = cert_pattern_exact(conv, sigma, rays, p, q, terms, rank, species, K=K)
        print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed, max |coef| {mx} ({time.time()-t0:.0f}s)", flush=True)
        if negs and os.environ.get('NEGOUT'):
            import pickle; pickle.dump(negs, open(os.environ['NEGOUT'] + '_' + '_'.join(str(v) for v in sigma) + '.pkl', 'wb'))
