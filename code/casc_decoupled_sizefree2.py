"""Size-free unsafe mechanisms for a placement, searched at a size where each core is the UNIQUE maximum.
For each critical core: take the first critical size of the scan at which the core's largest root W* beats every other core;
for each rung-kind combination (spec, as in casc_decoupled_newton.py): the monomials whose coefficient at the rung vertex is
negative at 0.9999 W* and positive at 1.0001 W* are candidates; for each, casc_sizefree_core.sizefree_target tests labels,
symbolic coefficient = core x (positive for W > 0), a numeric cross-check at a larger size, and integer weights with no
competitor over the generic support.  Usage: casc_decoupled_sizefree2.py phos formulas.pkl scan.pkl spec [cap] [only]
 only: optional comma-separated indices of cores (in printed order) to treat."""
import sys, itertools, pickle, sympy as sp
import casc_decoupled_newton_lib as L
import casc_sizefree_core as S
from casc_hull import load
PH = sys.argv[1].split(","); FP = sys.argv[2]; SP = sys.argv[3]; SPEC = sys.argv[4]
CAP = int(sys.argv[5]) if len(sys.argv) > 5 else 64; ONLY = set(map(int, sys.argv[6].split(","))) if len(sys.argv) > 6 else None
T = len(PH); n = sp.symbols(f"n0:{T}", positive=True); W = S.W; loc = {f"n{i}": n[i] for i in range(T)}; loc["W"] = W
LONE = ["f", "f0", "f1", "rb", "b"]; opts = {t: LONE for t in range(T)}
for part in SPEC.split(";"):
    if part.strip(): t, ks = part.split(":"); opts[int(t)] = ks.split(",")
crit = pickle.load(open(SP, "rb"))["crit"]; groups = {}
for k, pts in crit.items(): groups.setdefault(L.core_of(sp.sympify(k, locals=loc), n, W), []).extend(pts)
def root(cg, ns):
    p = sp.Poly(cg.subs(dict(zip(n, ns))), W); return max(float(sp.re(r)) for r in p.nroots() if abs(sp.im(r)) < 1e-12)
_, _, F, sig = load(FP); gen = sorted({tuple(sorted(m, key=str)) for m, c in F})
print(f"{FP}: {len(F)} formulas, {len(groups)} cores", flush=True)
summary = []
for ci, cg in enumerate(sorted(groups, key=str)):
    if ONLY is not None and ci not in ONLY: continue
    uniq = None
    for s in sorted(set(groups[cg]), key=lambda s: (sum(s), s)):
        r = root(cg, s)
        if all(root(c2, s) < r - 1e-9 for c2 in groups if c2 != cg): uniq = s; break
    print(f"\n[{ci}] core {sp.factor(cg)}; unique-max size {uniq}", flush=True)
    if uniq is None: summary.append((ci, "no unique-max size")); continue
    ns = uniq; Wst = root(cg, ns); found = None; tried = 0
    for kinds in itertools.product(*[opts[t] for t in range(T)]):
        tried += 1
        if tried > CAP: break
        cb = []
        for t in range(T):
            cb += ([(-1, 0, -2)] + [(-1, -1, -2)] * (ns[t] - 1)) if kinds[t] == "r0" else [S.VS[kinds[t]]] * ns[t]
        lo, src = L.support_src(FP, F, list(ns), cb, Wst * (1 - 1e-4)); hi, _ = L.support_src(FP, F, list(ns), cb, Wst * (1 + 1e-4))
        cand = sorted([(v, mo) for mo, v in lo.items() if v < 0 and hi.get(mo, 0) > 0])
        for v, mo in cand:
            fi, asg_num = src[mo]
            res = S.sizefree_target(F, gen, fi, asg_num, ns, kinds, cg, Wst, T, quiet=True)
            if res: found = (kinds, mo, res); break
        if found: break
    if not found: print(f"   none in {tried - 1} kind combinations", flush=True); summary.append((ci, "none")); continue
    kinds, mo, res = found
    print(f"   kinds {kinds}, W* = {Wst:.6g}, target {mo}\n   labels {res['asg']}; coefficient = ({res['q']}) * core\n"
          f"   check at a larger size: numeric {res['num']:+.6g}, symbolic {res['sym']:+.6g}"
          + (f"\n   labels faithful only for n_t >= 2 on tiers {res['need2']}" if res['need2'] else "")
          + f"\n   SIZE-FREE: weights {res['weights']}, other {res['other']}, w(T) = {res['wT']}; {res['rows']} competitor rows, none reaches w(T)", flush=True)
    summary.append((ci, "size-free"))
print("\nSUMMARY", summary, flush=True)
