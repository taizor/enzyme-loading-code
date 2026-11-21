"""Memory-lean version of gencert.cert:
 * core_det_terms cached on disk (pickle per network);
 * one flux-direction pattern at a time (sigma given explicitly or all);
 * monomials sharded by hash into K buckets: each pass keeps only its bucket (memory / K, time x K).
Returns per pattern: number of monomials, wrong-signed monomials (list of (monomial, coefficient)) and certified flag."""
import os, sys, pickle, hashlib, itertools, time
from collections import defaultdict
import numpy as np
from scipy.linalg import null_space
from combdet import core_det_terms
from enzymatic import build
from poscheck import mono_mul
from gencert import conformal_rays, MODULES

CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cache")


def terms_cached(conv, clamped):
    os.makedirs(CACHE, exist_ok=True)
    key = hashlib.md5(repr((conv, tuple(clamped))).encode()).hexdigest()[:16]
    fn = os.path.join(CACHE, f"terms_{key}.pkl")
    crn, species = build(conv)
    keep = [i for i, s in enumerate(species) if s not in clamped]
    nu_p, nu_m = crn.nu_p[keep], crn.nu_m[keep]; species = [species[i] for i in keep]
    if os.path.exists(fn):
        terms, rank = pickle.load(open(fn, "rb"))
    else:
        terms, rank = core_det_terms(nu_p, nu_m); pickle.dump((dict(terms), rank), open(fn, "wb"))
    return terms, rank, species


def patterns(conv):
    subs = sorted({s for _, S, P in conv for s in (S, P)})
    Sc = np.zeros((len(subs), len(conv)))
    for c, (_, S, P) in enumerate(conv): Sc[subs.index(S), c] -= 1; Sc[subs.index(P), c] += 1
    Kc = null_space(Sc); out = []
    for sigma in itertools.product([1, -1], repeat=len(conv)):
        sigma = np.array(sigma); rays = conformal_rays(Kc, sigma)
        if rays and all(any(r[c] != 0 for r in rays) for c in range(len(conv))): out.append((tuple(int(v) for v in sigma), rays))
    return out


def cert_pattern(conv, sigma, rays, weights, terms, rank, species, clamped=(), K=1, keep_neg=200):
    enz = sorted({E for E, _, _ in conv} - set(clamped))
    cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    Jalts = {c: [((f"l{k}", 1),) for k, r in enumerate(rays) if r[c] != 0] for c in range(len(conv))}
    Jcoef = {c: [abs(r[c]) for r in rays if r[c] != 0] for c in range(len(conv))}
    sg = (-1) ** rank; nmono = 0; negs = []; nneg = 0
    for shard in range(K):
        poly = defaultdict(float)
        for (ch, comp), coeff in terms.items():
            # concentration part first; shard on it (identical full monomials share their x-part)
            xalts = [((), 1.0)]
            for s_ in comp:
                nm = species[s_]
                alts = ([(((f"u_{nm}", 1),), 1.0)] + [(((cc, 1),), float(weights.get(cc, 1))) for cc in cpl[nm]]) if nm in cpl else [(((nm, 1),), 1.0)]
                xalts = [(mono_mul(xm, a), xc * ac) for xm, xc in xalts for a, ac in alts]
            if K > 1:
                xalts = [(xm, xc) for xm, xc in xalts if hash(xm) % K == shard]
                if not xalts: continue
            parts = [((), float(coeff))]
            for r, kind in ch:
                c = r // 2; s = sigma[c]
                if (kind == "f") == (s > 0):
                    other = f"b{r}" if kind == "f" else f"f{r}"
                    alts = [(((other, 1),), 1.0)] + list(zip(Jalts[c], Jcoef[c]))
                else:
                    alts = [((((f"b{r}" if kind == "b" else f"f{r}"), 1),), 1.0)]
                parts = [(mono_mul(pm, a), pc * ac) for pm, pc in parts for a, ac in alts]
            for xm, xc in xalts:
                for pm, pc in parts:
                    poly[mono_mul(pm, xm)] += pc * xc
        scale = max((abs(v) for v in poly.values()), default=1.0)
        for k_, v in poly.items():
            if abs(v) <= 1e-9 * scale: continue
            nmono += 1
            if sg * v < 0:
                nneg += 1
                if len(negs) < keep_neg: negs.append((k_, sg * v))
        del poly
        if K > 1 and os.environ.get('PROG'): print(f'      shard {shard+1}/{K} done, wrong so far {nneg}', flush=True)
    return nmono, nneg, negs


if __name__ == "__main__":
    name = sys.argv[1]; W = float(sys.argv[2]); K = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    only = sys.argv[4] if len(sys.argv) > 4 else "all"          # "all" | "forward" | comma list of sigmas "1,1,..;-1,.."
    os.environ.setdefault("PYTHONHASHSEED", "0")
    conv = MODULES[name]; weights = {f"{E}:{S}": W for E, S, _ in conv}
    t0 = time.time(); terms, rank, species = terms_cached(conv, ()); print(f"{name}: {len(terms)} core terms, rank {rank} ({time.time()-t0:.0f}s)", flush=True)
    pats = patterns(conv)
    if only == "forward": pats = [p for p in pats if all(v > 0 for v in p[0])]
    elif only != "all":
        want = [tuple(int(v) for v in s.split(",")) for s in only.split(";")]; pats = [p for p in pats if p[0] in want]
    print(f"{len(pats)} flux-direction patterns to check at loading <= 1/{W:g}", flush=True)
    for sigma, rays in pats:
        t1 = time.time(); nm, nn, negs = cert_pattern(conv, sigma, rays, weights, terms, rank, species, K=K)
        print(f"   sigma {sigma}: {nm} monomials, {nn} wrong-signed ({time.time()-t1:.0f}s)", flush=True)
        if negs and os.environ.get('NEGOUT'):
            import pickle; pickle.dump(negs, open(os.environ['NEGOUT'] + '_' + '_'.join(str(v) for v in sigma) + '.pkl', 'wb'))
            for k_, v in sorted(negs, key=lambda t: t[1])[:3]: print('      ', round(v, 6), k_, flush=True)
