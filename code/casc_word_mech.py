"""Mechanism for a Conjecture-19 word on T tiers (one phosphatase): target chain monomial from the letter rule, rung kinds
and species indices found numerically, coefficient confirmed symbolically (= c * (W - K_w) or c * (W + 1)(W - K_w)).
Letter rule: tier 0 -> u_E1, PX0 (or X0, KX0 if the word starts with d); middle tier t -> X if its letter is the one just
before d, PX for f, KX for g / m; last tier -> X and PX if the word ends with d, else KX and PX.
Usage: casc_word_mech.py T formulas.pkl "f d g m g m" ["g m f d g m" ...]   -> prints and appends to casc_word_mech_T{T}.pkl"""
import sys, os, itertools, pickle, sympy as sp, numpy as np
import casc_unsafe_proof as U
from casc_hull import load, W
from casc_grammar2 import ev
T = int(sys.argv[1]); d = pickle.load(open(sys.argv[2], "rb")); n = sp.symbols(f"n0:{T}", positive=True); U.NS[0] = n
key = lambda m: tuple(sorted(set(m), key=str))
sig = None
for m_, c_ in d["formulas"]:          # sign normalisation as casc_hull.load, but parsing lazily (T = 6 has 40M characters)
    if sum(1 for v in m_ if v[0] != "u") == 1 and any(v[0] == "X" and v[1] == T - 1 for v in m_) and len(set(v for v in m_ if v[0] == "u")) == len(m_) - 1:
        sig = int(sp.sign(sp.sympify(c_))); break
RAW = {key(m): c for m, c in d["formulas"] if len(set(m)) == len(m)}
class _FM(dict):
    def get(self, k):
        if k not in self and k in RAW: self[k] = sp.expand(sig * sp.sympify(RAW[k]))
        return dict.get(self, k)
FM = _FM()
VX = {"F10m1": (1, 0, -1), "B0m2": (-1, 0, -2), "F11m1": (1, 1, -1), "F100": (1, 0, 0), "Bm1m2": (-1, -1, -2)}
def target(word):
    lets = word.split(); di = lets.index("d"); tl = [x for x in lets if x != "d"]     # tl[t-1] = letter of tier t
    before = tl[di - 1] if di > 0 else None; bt = di                                  # tier index of the letter before d
    sp_ = [("X", 0, 1), ("KX", 0, 1)] if di == 0 else [("u", "E1"), ("PX", 0, 1)]
    for t in range(1, T - 1):
        L = tl[t - 1]
        sp_.append(("X", t, 1) if t == bt else (("PX", t, 1) if L == "f" else ("KX", t, 1)))
    sp_ += [("X", T - 1, 1), ("PX", T - 1, 1)] if bt == T - 1 else [("KX", T - 1, 1), ("PX", T - 1, 1)]
    return key(sp_)
def pos(kinds, ns, t, i):
    D, al, be = VX[kinds[t]]; x = D * i; return x, x + al, x + be, D * ns[t]
def idxv(ns, t, i): return {"top": ns[t] - 1, "N": ns[t]}.get(i, i)
def numval(f, syms, asg, kinds, ns, Wv):
    vals = []
    for s in syms:
        st = str(s)
        if st[0] == "k": vals.append(pos(kinds, ns, int(st[1:]), 0)[3]); continue
        kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; t, lab = map(int, st[1:].split("_"))
        x, p, q, _ = pos(kinds, ns, t, idxv(ns, t, asg[(kind, t, lab)])); vals.append({"X": x, "KX": p, "PX": q}[kind])
    return f(Wv, *vals)
PTS = [(tuple([2, 3, 2, 3, 2, 3, 2][:T]), 7.3), (tuple([2, 3, 2, 3, 2, 3, 2][:T]), 11.9), (tuple([3, 2, 4, 2, 3, 2, 3][:T]), 5.1), (tuple([3, 2, 4, 2, 3, 2, 3][:T]), 13.7)]
out = pickle.load(open(f"casc_word_mech_T{T}.pkl", "rb")) if os.path.exists(f"casc_word_mech_T{T}.pkl") else {}
for word in sys.argv[3:]:
    tg = target(word); c = FM.get(tg)
    if c is None: print(word, "target", tg, "has no formula"); continue
    K = sp.expand(ev(tuple(word.split()), list(n))); Kf = sp.lambdify([W] + list(n), [W - K, (W + 1) * (W - K)])
    labs = [v for v in tg if v[0] != "u"]; syms = sorted([x for x in c.free_symbols if x != W], key=str); f = sp.lambdify([W] + syms, c)
    def opts(v):
        if v[1] == T - 1 and v[0] == "X": return [0, "N"]
        if v[1] in (0, T - 1): return [0, "top"]
        return [0]
    hit = None
    for idxs in itertools.product(*[opts(v) for v in labs]):
        asg = dict(zip(labs, idxs))
        if len({(v[0], v[1], idxv((9,) * T, v[1], i)) for v, i in asg.items()}) < len(labs): continue
        for kinds in itertools.product(["F10m1", "Bm1m2"], *[["F10m1", "B0m2"]] * (T - 2), ["F11m1", "F100", "B0m2", "F10m1"]):
            r = np.array([[numval(f, syms, asg, kinds, ns, Wv) / v for v in Kf(Wv, *ns)] for ns, Wv in PTS])
            for j in range(2):
                if r[0, j] > 1e-9 and abs(r[0, j] - r[1, j]) < 1e-9 * r[0, j] and abs(r[2, j] - r[3, j]) < 1e-9 * abs(r[2, j]):
                    val = U.coef_at(c, asg, U.posf_of(kinds)); ratio = sp.factor(sp.cancel(val / [W - K, (W + 1) * (W - K)][j]))
                    if not ratio.has(W) and ratio.is_positive is not False: hit = (kinds, asg, j, ratio); break
            if hit: break
        if hit: break
    print(f"{word}: K = {sp.factor(K)}\n    target {tg}\n    {'kinds %s, indices %s, coefficient = %s * %s' % (hit[0], hit[1], hit[3], ['(W - K)', '(W + 1)(W - K)'][hit[2]]) if hit else 'NO VERTEX FOUND'}", flush=True)
    if hit: out[word] = dict(target=tg, kinds=hit[0], asg=hit[1], form=hit[2], ratio=str(hit[3]), K=str(K))
pickle.dump(out, open(f"casc_word_mech_T{T}.pkl", "wb"))
