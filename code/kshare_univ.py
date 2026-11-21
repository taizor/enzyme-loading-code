"""Universal formulas for kinase sharing on T tiers, placement S (see kshare.py).
Variables: ('u', enzyme) for E/K/F{t}/T{t};  ('X', t, lab) free form;  ('C', t, r, lab) complex with kinase r of tier t;
('FC', t, lab) complex with F{t}.  Symbols: positions '{x|c<r>|f}{t}_{lab}_{j}' (j < m_t), kappa_t 'k{t}_{j}'.
Screening: the coefficient is evaluated numerically (random rows, random W) by Cauchy-Binet; only nonzero patterns are
expanded symbolically (symengine).  Usage: kshare_univ.py T "S" out.pkl [nproc]"""
import sys, itertools, pickle, time, numpy as np, symengine as se
from multiprocessing import Pool
from kshare import spec, phos
W = se.Symbol("W")
def setup(T, S):
    kin, enz = spec(T, S); tops = [f"T{t}" for t in range(T - 1)]
    lawnames = [e for e in enz] + [f"U{t}" for t in range(T)]; D = len(lawnames); li = {n: i for i, n in enumerate(lawnames)}
    m = [len(kin[t]) for t in range(T)]
    return dict(T=T, S=S, kin=kin, enz=enz, tops=tops, D=D, li=li, m=m)
def law(Sx, v):
    L = [0] * Sx["D"]; li = Sx["li"]
    def enzlaw(k):
        if k[0] == "T": return {f"U{int(k[1:])}": 1}
        return {k: 1}
    if v[0] == "u":
        for k, c in enzlaw(v[1]).items(): L[li[k]] += c
        return L
    t = v[1]; L[li[f"U{t}"]] += 1
    if v[0] == "C":
        for k, c in enzlaw(Sx["kin"][t][v[2]]).items(): L[li[k]] += c
    if v[0] == "FC": L[li[phos(t)]] += 1
    return L
def carrier(Sx, v):
    if v[0] == "C": return Sx["kin"][v[1]][v[2]]
    if v[0] == "FC": return phos(v[1])
    return None
class Rows:
    """symbolic (symengine) or numeric rows, built lazily."""
    def __init__(self, Sx, num=None):
        self.Sx = Sx; self.num = num; D = Sx["D"]; self.e = {n: [1 if i == j else 0 for j in range(D)] for n, i in Sx["li"].items()}
        self.z = {}
        for k in Sx["enz"]: self.z[k] = self.e[k]
        for t in range(Sx["T"] - 1): self.z[f"T{t}"] = self.form(t, self.sym(f"k{t}", Sx["m"][t]))
    def sym(self, base, m):
        if self.num is not None: return [self.num.setdefault(f"{base}_{j}", np.random.uniform(-3, 3)) for j in range(m)]
        return [se.Symbol(f"{base}_{j}") for j in range(m)]
    def d(self, t):
        return [[a - b for a, b in zip(self.z[k], self.z[phos(t)])] for k in self.Sx["kin"][t]]
    def comb(self, base, t, pos):
        out = list(base); E_ = self.z[self.Sx["kin"][t][0]]; U = self.e[f"U{t}"]
        out = [o - a + u for o, a, u in zip(out, E_, U)]
        for p, dv in zip(pos, self.d(t)): out = [o + p * x for o, x in zip(out, dv)]
        return out
    def form(self, t, pos): return self.comb([0] * self.Sx["D"], t, pos)
    def row(self, v):
        if v[0] == "E": return self.z[v[1]]
        t = v[1]; m = self.Sx["m"][t]
        if v[0] == "X": return self.form(t, self.sym(f"x{t}_{v[2]}", m))
        if v[0] == "C": return self.comb(self.z[self.Sx["kin"][t][v[2]]], t, self.sym(f"c{v[2]}{t}_{v[3]}", m))
        return self.comb(self.z[phos(t)], t, self.sym(f"f{t}_{v[2]}", m))
def cb_terms(Sx, mono):
    def cols(v):
        if v[0] == "u": return [(("E", v[1]), 0)]
        out = [(v, 0)]; c = carrier(Sx, v)
        if c: out.append((("E", c), 1))
        return out
    seen = set()
    for ch in itertools.product(*[cols(v) for v in mono]):
        cs = [c for c, _ in ch]
        if len(set(cs)) < len(cs): continue
        key = tuple(sorted(zip(map(str, cs), map(str, mono))))
        if key in seen: continue
        seen.add(key)
        Lm = np.array([law(Sx, ("u", c[1])) if c[0] == "E" else law(Sx, c) for c in cs], dtype=float)
        dl = int(round(np.linalg.det(Lm)))
        if dl: yield cs, dl, sum(k for _, k in ch)
def numeric(Sx, mono, rows, Wv):
    tot = 0.0
    for cs, dl, k in cb_terms(Sx, mono):
        tot += dl * np.linalg.det(np.array([rows.row(c) for c in cs], dtype=float)) * Wv ** k
    return tot
def det_df(M):
    n = len(M); memo = {}
    def rec(r, mask):
        if r == n: return se.Integer(1)
        if (r, mask) in memo: return memo[(r, mask)]
        tot = se.Integer(0)
        for c in range(n):
            if mask >> c & 1 and M[r][c] != 0:
                k = bin(mask & ((1 << c) - 1)).count("1"); tot += (-1) ** k * M[r][c] * rec(r + 1, mask & ~(1 << c))
        memo[(r, mask)] = se.expand(tot); return memo[(r, mask)]
    return rec(0, (1 << n) - 1)
def symbolic(Sx, mono, rows):
    tot = se.Integer(0)
    for cs, dl, k in cb_terms(Sx, mono): tot += dl * det_df([rows.row(c) for c in cs]) * W ** k
    return se.expand(tot)
def items(Sx):
    it = [("u", e) for e in Sx["enz"] + Sx["tops"]]
    for t in range(Sx["T"]):
        it.append(("X", t)); it += [("C", t, r) for r in range(Sx["m"][t])]; it.append(("FC", t))
    return it
def patterns(Sx):
    its = items(Sx); D = Sx["D"]
    for combo in itertools.combinations_with_replacement(range(len(its)), D):
        cnt = {}
        for i in combo: cnt[i] = cnt.get(i, 0) + 1
        per = []; ok = True
        for i, k in cnt.items():
            it = its[i]
            if it[0] == "u":
                if k > 1: ok = False; break
                per.append([[it]]); continue
            if it[0] == "X":
                if k > 1: ok = False; break
                per.append([[("X", it[1], 1)]]); continue
            opts = []
            for part in ([(1,) * k] + ([(2,) + (1,) * (k - 2)] if k >= 2 else []) + ([(2, 2) + (1,) * (k - 4)] if k >= 4 else [])):
                mm = []
                for lab, mult in enumerate(part, 1): mm += [it + (lab,)] * mult
                opts.append(mm)
            per.append(opts)
        if not ok: continue
        # quick necessary condition: per tier at most m_t + 2 variables (laws in U_t, F_t, kinases)
        for choice in itertools.product(*per):
            yield tuple(v for part in choice for v in part)
_S = None; _R = []
def _init(T, S):
    global _S, _R; _S = setup(T, S); np.random.seed(7)
    _R = [Rows(_S, num={}) for _ in range(2)]; _S["Wv"] = [1.37, 2.71]
def matchable(Sx, mono):
    """necessary for a nonzero Cauchy-Binet term: the variables can be matched to distinct conservation laws in their
    supports (a species column's law support is contained in its variable's)."""
    L = [law(Sx, v) for v in mono]; D = Sx["D"]; match = [-1] * D
    def aug(i, seen):
        for j in range(D):
            if L[i][j] and not seen[j]:
                seen[j] = True
                if match[j] < 0 or aug(match[j], seen): match[j] = i; return True
        return False
    return all(aug(i, [False] * D) for i in range(len(mono)))
def _screen(mono):
    if not matchable(_S, mono): return None
    v = [numeric(_S, mono, _R[i], _S["Wv"][i]) for i in range(2)]
    return mono if max(abs(x) for x in v) > 1e-9 else None
def _sym(mono): return mono, str(symbolic(_S, mono, Rows(_S)))
if __name__ == "__main__":
    T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",") if x != ""}; out = sys.argv[3]
    NP = int(sys.argv[4]) if len(sys.argv) > 4 else 2; t0 = time.time()
    Sx = setup(T, S); keep = set(); nraw = 0
    with Pool(NP, initializer=_init, initargs=(T, S)) as pool:
        gen = patterns(Sx)
        while True:
            batch = list(itertools.islice(gen, 400000))
            if not batch: break
            nraw += len(batch)
            keep.update(p for p in pool.imap_unordered(_screen, batch, chunksize=2000) if p is not None)
            print(f"   {nraw} raw patterns screened, {len(keep)} nonzero ({time.time()-t0:.0f}s)", flush=True)
        keep = sorted(keep, key=str)
        print(f"T = {T}, S = {sorted(S)}, kinases {Sx['kin']}, D = {Sx['D']}: {nraw} raw, {len(keep)} numerically nonzero ({time.time()-t0:.0f}s)", flush=True)
        res = list(pool.imap_unordered(_sym, keep, chunksize=20))
    res = [(m, c) for m, c in res if c != "0"]
    print(f"   {len(res)} symbolic nonzero formulas ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(dict(T=T, S=sorted(S), kin=Sx["kin"], m=Sx["m"], formulas=res), open(out, "wb"))
