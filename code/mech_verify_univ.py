"""Independent check of the T-tier mechanisms of mech_transfer_T{T}.pkl with the universal-formula engine (casc_univ_se):
compute the target's universal coefficient, substitute the vertex positions (tier 0: kappa_0 and positions from the
corner; middle tier t: xi_t = sign * n_t (X, KX) or sign * n_t - 1 (PX); last tier: positions from the corner) and compare
with c (W - K_w) / c (W + 1)(W - K_w).  Usage: python3 mech_verify_univ.py T"""
import sys, pickle, itertools, sympy as sp, symengine as se
from casc_univ import setup
from casc_univ_se import se_rows, coefficient_se
T = int(sys.argv[1]); MECH = pickle.load(open(f"mech_transfer_T{T}.pkl", "rb"))
S = setup(T, ["P"] * T); R = se_rows(S); n = sp.symbols(f"n0:{T}"); W = sp.Symbol("W")
def sigma():
    for us in itertools.combinations(S["enz"], S["D"] - 1):
        c = coefficient_se(S, R, tuple(("u", E) for E in us) + (("X", T - 1, 1),))
        if c != 0: return 1 if float(c.subs({se.Symbol("W"): 1})) > 0 else -1
sg = sigma(); SYM = {"X": "x", "KX": "p", "PX": "q"}
loc = {f"n{i}": n[i] for i in range(T)}
for word, M in MECH.items():
    mono = []
    for k, l in M["E0"]: mono.append(("u", "E1") if k == "u" else (k, 0, l))
    for t, k in enumerate(M["mids"], 1): mono.append((k, t, 1))
    for k, l in M["EL"]: mono.append((k, T - 1, l))
    c = sp.sympify(str(coefficient_se(S, R, tuple(mono)))) * sg
    sub = {}
    kap0, pos0 = M["c0"]; kap0 = sp.sympify(str(kap0), locals=loc)
    sub[sp.Symbol("k0")] = kap0
    specs0 = [(k, l) for k, l in M["E0"] if k != "u"]
    for (k, l), p in zip(specs0, pos0): sub[sp.Symbol(f"{SYM[k]}0_{l}")] = sp.sympify(str(p), locals=loc)
    for t, (k, s) in enumerate(zip(M["mids"], M["signs"]), 1):
        xi = s * n[t] if k != "PX" else s * n[t] - 1
        sub[sp.Symbol(f"k{t}")] = 0; sub[sp.Symbol(f"{SYM[k]}{t}_1")] = xi
    cL = M["cL"] if isinstance(M["cL"], tuple) else (M["cL"],)
    for (k, l), p in zip(M["EL"], cL): sub[sp.Symbol(f"{SYM[k]}{T - 1}_{l}")] = sp.sympify(str(p), locals=loc)
    val = sp.expand(c.subs(sub)); K = sp.sympify(M["K"], locals=loc)
    base = (W - K) if M["form"] == "W - K" else (W + 1) * (W - K)
    r = sp.cancel(val / base)
    print(f"{word:18s} universal coefficient at the vertex / {M['form']} = {r}", flush=True)
