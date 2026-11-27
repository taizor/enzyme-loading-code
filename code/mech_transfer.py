"""Mechanisms of Conjecture-19 words from the 4-state transfer: letter-rule target (casc_word_mech.py), search over hull
vertices (tier-0 corner, middle signs, last-tier corner) for a vertex where the target's coefficient equals
c * (W - K_w) with c a positive constant (or c (W+1)(W - K_w)).  Symbolic in n (sympy).
Usage: python3 mech_transfer.py T "f d g m g m" ...   (no words: all critical words of words_crit.py are passed explicitly)"""
import sys, itertools, pickle, os, sympy as sp
from casc_grammar2 import ev
T = int(sys.argv[1]); WORDS_IN = sys.argv[2:]
sys.argv = [sys.argv[0], str(T)]
import tight_check as TC
n = TC.nS; W = TC.Ws; L = T - 2
def target(word):
    lets = word.split(); di = lets.index("d"); tl = [x for x in lets if x != "d"]; bt = di
    E0 = [("X", 1), ("KX", 1)] if di == 0 else [("u", 0), ("PX", 1)]
    mids = []
    for t in range(1, T - 1):
        Lt = tl[t - 1]; mids.append("X" if t == bt else ("PX" if Lt == "f" else "KX"))
    EL = [("X", 1), ("PX", 1)] if bt == T - 1 else [("KX", 1), ("PX", 1)]
    return E0, mids, EL
def midS(kind, sgn, t):
    nn = n[t]; xi = sgn * nn if kind != "PX" else sgn * nn - 1
    if kind == "X": return sp.Matrix([[1, -xi, 0, 0], [0, -xi, 0, 0], [0] * 4, [0] * 4])
    if kind == "KX": return sp.Matrix([[1, -xi, 0, 0], [0, -(xi + 1), 0, 0], [0, 0, -1, xi], [0, 0, 0, W + xi + 1]])
    return sp.Matrix([[1, -xi, 1, W - xi], [0, -(xi + 1), 0, -(xi + 1)], [0] * 4, [0] * 4])
def corners_left_lab(E):
    nn = n[0]; uniq = [(k, l) for k, l in E if k != "u"]
    for kap in (0, nn):
        for pos in itertools.product(*[TC.box(k, nn) for k, l in uniq]):
            xi = dict(zip(uniq, [p - kap for p in pos]))
            yield (kap, pos), sp.Matrix([TC.left_vec([(k, l, 0 if k == "u" else xi[(k, l)]) for k, l in E])])
def corners_right_lab(E):
    nn = n[T - 1]
    for pos in itertools.product(*[TC.box(k, nn) for k, l in E]):
        yield pos, sp.Matrix(TC.right_vec([(k, l, x) for (k, l), x in zip(E, pos)]))
out = {}
for word in WORDS_IN:
    E0, mids, EL = target(word); K = sp.expand(ev(tuple(word.split()), list(n))); hit = None
    for (c0, lv) in corners_left_lab(E0):
        for sg in itertools.product((1, -1), repeat=L):
            v = lv
            for t, (k, s) in enumerate(zip(mids, sg), 1): v = v * midS(k, s, t)
            for (cL, rv) in corners_right_lab(EL):
                g = sp.expand((v * rv)[0])
                if g == 0: continue
                for form, base in (("W - K", W - K), ("(W+1)(W - K)", (W + 1) * (W - K))):
                    r = sp.cancel(g / base)
                    if r.is_number and r > 0: hit = (c0, sg, cL, form, r); break
                if hit: break
            if hit: break
        if hit: break
    print(f"{word:18s} target E0 {E0} mid {mids} EL {EL}\n    " + (f"tier-0 corner (kappa, pos) {hit[0]}, middle signs {hit[1]}, last corner {hit[2]}: coefficient = {hit[4]} * {hit[3]}" if hit else "NO VERTEX FOUND"), flush=True)
    if hit: out[word] = dict(E0=E0, mids=mids, EL=EL, c0=hit[0], signs=hit[1], cL=hit[2], form=hit[3], ratio=int(hit[4]), K=str(K))
pickle.dump(out, open(f"mech_transfer_T{T}.pkl", "wb"))
