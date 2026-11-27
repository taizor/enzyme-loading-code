"""Unsafe side of Conjecture 64 for a given T without universal formulas:
 for each conjectured form (ksp_rule.all_forms) and its canonical target (spec list in a jobs file):
 (1) find a realizable corner where the target's vertex value equals Q (local search from a start corner, exact check),
 (2) LP weights against ALL matchable patterns of kshare_gen (a superset of the nonzero formulas -> conservative),
 (3) write a mechanism file for kshare_mech_check.py.
Usage: KS_PH=.. ksp_unsafe_general.py T jobs.txt   (lines: spec <TAB> start corner dict <TAB> Q)"""
import sys, re, ast, itertools, random, numpy as np, sympy as sp
from scipy.optimize import linprog
T = int(sys.argv[1]); jobs = sys.argv[2]; sys.argv = [sys.argv[0], str(T), "1", "1"]
import ksp_family as F, kshare_univ as U, kshare_gen as GEN
NS = sp.symbols(f"n0:{T}"); WS = sp.Symbol("W"); loc = {f"n{t}": NS[t] for t in range(T)}; loc["W"] = WS
def exact_value(dd, syms, nz):
    nS = len(syms) - 1; tier_sym = [F.tier_of(s_.rsplit("_", 1)[0]) for s_ in syms[:-1]]; val = {}
    for e, v in dd.items():
        if any(e[kk] > 0 and not nz[kk] for kk in range(nS)): continue
        agg = [0] * (T + 1)
        for kk in range(nS): agg[tier_sym[kk]] += e[kk]
        agg[T] = e[nS]; agg = tuple(agg); val[agg] = val.get(agg, 0) + v
    return {a: v for a, v in val.items() if v}
def find_corner(mono, start, Qs, D=3):
    c = str(U.symbolic(F.Sx, mono, U.Rows(F.Sx)))
    syms = sorted(set(re.findall(r"[a-zA-Z]\w*", c)) - {"W"}) + ["W"]; nS = len(syms) - 1
    dd = F.parse_poly(c, syms); E = np.array(list(dd.keys())); C = np.array([float(v) for v in dd.values()])
    heads = {}
    for kk, s_ in enumerate(syms[:-1]):
        head, j = s_.rsplit("_", 1); heads.setdefault(head, {})[int(j)] = kk
    byt = {}
    for h in heads: byt.setdefault(F.tier_of(h), []).append(h)
    tiers = sorted(byt); opts = {t: F.tier_options(t, byt[t]) for t in tiers}
    tier_sym = np.array([F.tier_of(s_.rsplit("_", 1)[0]) for s_ in syms[:-1]])
    Q = sp.Poly(sp.sympify(Qs, locals=loc), *NS, WS); target = {tuple(mm): int(v) for mm, v in Q.terms()}
    Qf = sp.lambdify(list(NS) + [WS], Q.as_expr())
    random.seed(1); pts = [([random.randint(2, 9) for _ in range(T)], random.randint(3, 50)) for _ in range(3)]
    def nzof(ch):
        nz = np.zeros(nS, bool)
        for t in tiers:
            for h, pt in zip(byt[t], ch[t]):
                for j, kk in heads[h].items(): nz[kk] = bool(pt[j])
        return nz
    def num_ok(ch):
        nz = nzof(ch); act = ~((E[:, :nS] > 0) & ~nz[None, :]).any(axis=1)
        for n, w in pts:
            nv = np.array([n[t] for t in tier_sym], float)
            v = float((C[act] * np.prod(nv[None, :] ** E[act][:, :nS], axis=1) * w ** E[act][:, nS]).sum())
            if abs(v - Qf(*n, w)) > 1e-6 * max(1, abs(Qf(*n, w))): return False
        return True
    st = {}
    for t in tiers:
        g = tuple(start.get(h, None) for h in byt[t])
        st[t] = g if g in opts[t] else opts[t][0]
    for d in range(D + 1):
        for ts in itertools.combinations(tiers, d):
            for choice in itertools.product(*[opts[t] for t in ts]):
                ch = dict(st); ch.update(dict(zip(ts, choice)))
                if num_ok(ch) and exact_value(dd, syms, list(nzof(ch))) == target:
                    return {h: p for t in tiers for h, p in zip(byt[t], ch[t])}
    return None
def stem(v): return v if v[0] == "u" else v[:-1]
def keys_of(pats):
    """a pattern's competitor rows depend only on the multiset of (stem, multiplicity, label==1) of its variables"""
    K = set()
    for mono in pats:
        labs = set(mono)
        K.add(tuple(sorted(((stem(v), mono.count(v), v[-1] if v[0] != "u" else 0) for v in labs), key=str)))
    return K
def weights(target, keys):
    slots = sorted(set(target), key=str); tvec = np.r_[np.ones(len(slots)), 0]; rows = set()
    for key, rest in keys:
        labs = [(st_ + (lab,)) if st_[0] != "u" else st_ for st_, mu, lab in key]; mult = {v: mu for v, (st_, mu, lab) in zip(labs, key)}
        opts = [[None] + [s for s in slots if (s[0] == "u" and v == s) or (s[0] != "u" and v[:-1] == s[:-1])] for v in labs]
        if all(len(o) == 1 for o in opts):
            rows.add(tuple([0] * len(slots) + [sum(mult.values()) + rest])); continue
        for ch in itertools.product(*opts):
            used = [s for s in ch if s is not None]
            if len(used) != len(set(used)): continue
            vec = [0] * (len(slots) + 1); vec[-1] = rest
            for v, s in zip(labs, ch):
                if s is None: vec[-1] += mult[v]
                else: vec[slots.index(s)] += mult[v]
            if not (rest == 0 and None not in ch and sorted(used, key=str) == slots and all(mult[v] == 1 for v in labs)): rows.add(tuple(vec))
    R = np.array(sorted(rows), float)
    res = linprog(np.r_[np.zeros(len(slots)), -1.0], A_ub=-(tvec[None, :] - R), b_ub=-np.ones(len(R)),
                  bounds=[(-100, 100)] * len(slots) + [(-100, -1)], method="highs")
    if res.status != 0: return None, len(R)
    for sc in (1, 2, 4, 8):
        w = np.round(res.x * sc)
        if np.all((tvec - R) @ w >= 1): return dict(zip(slots, [int(x) for x in w[:-1]])), int(w[-1]), len(R)
    return None, len(R)
if __name__ == "__main__":
    import time; t0 = time.time()
    JOBS = [l.rstrip("\n").split("\t") for l in open(jobs)]
    TST = set()
    for spec, _, _ in JOBS:
        i_, base_, k_, f_ = spec.split(";"); base_ = base_.split(",")
        for v in [F.species(base_[t], t) for t in range(T)] + [F.species("C1", int(k_)), F.species("FC", int(f_))]: TST.add(stem(v))
    keys = set(); npat = 0
    for p in GEN.gen(F.Sx):
        npat += 1; mono = tuple(p); rest = 0; kk = []
        for v in set(mono):
            if stem(v) in TST: kk.append((stem(v), mono.count(v), v[-1] if v[0] != "u" else 0))
            else: rest += mono.count(v)
        keys.add((tuple(sorted(kk, key=str)), rest))
    print(f"T = {T}: {npat} matchable patterns, {len(keys)} competitor keys ({time.time()-t0:.0f}s)", flush=True)
    mechs = []
    for line in open(jobs):
        spec, start, Qs = line.rstrip("\n").split("\t"); start = ast.literal_eval(start)
        i, base, k, f = spec.split(";"); base = tuple(base.split(",")); k = int(k); f = int(f)
        mono = tuple(sorted([F.species(base[t], t) for t in range(T)] + [F.species("C1", k), F.species("FC", f)], key=str))
        assert len(set(mono)) == len(mono)
        corner = find_corner(mono, start, Qs)
        print(f"{spec}: corner found: {corner is not None} ({time.time()-t0:.0f}s)", flush=True)
        if corner is None: continue
        w = weights(mono, keys); print(f"   weights: {w[0] is not None}, rows {w[-1]} ({time.time()-t0:.0f}s)", flush=True)
        if w[0] is None: continue
        p = sp.Poly(sp.sympify(Qs, locals=loc), WS); b = sp.expand(-p.coeff_monomial(WS)); c = sp.expand(-p.coeff_monomial(1))
        vertex = {(h, F.tier_of(h)): tuple((f"n{F.tier_of(h)}" if x else "0") for x in pt) for h, pt in corner.items()}
        mechs.append({"K": f"(({b})+sqrt(({b})**2+4*({c})))/2", "target": list(mono), "vertex": vertex, "weights": w[0]})
    open(f"mech_ksp_T{T}_all.py", "w").write(repr({"S": list(range(T)), "mechs": mechs})); print(f"{len(mechs)} mechanisms written")
