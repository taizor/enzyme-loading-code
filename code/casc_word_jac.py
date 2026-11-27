"""True-Jacobian test of a word mechanism with RULE weights (no LP).  Cyclic order of the target species, starting at the
X species: the species of the tiers after it, then the last tier (KX_top then PX, or PX alone if the word ends with d),
then tier 0 (PX0, tied with the PX of a leading block of f's; for words starting with d: KX0 tied with KX1), then the
remaining middle tiers up to X.  Group i gets weight G - 2i (X and u_E1 share the top weight), all other species -G.
Usage: casc_word_jac.py T "word" NS [tau] [r1,r2]"""
import sys, pickle, mpmath as mp, sympy as sp
from casc_pos import network
from casc_state_check import rates, jac_sign, build_x
mp.mp.dps = 300
T = int(sys.argv[1]); word = sys.argv[2]; ns = [int(v) for v in sys.argv[3].split(",")]
tau = mp.mpf(sys.argv[4]) if len(sys.argv) > 4 else mp.mpf(100); RS = sys.argv[5].split(",") if len(sys.argv) > 5 else ["0.999", "1.001"]
M = pickle.load(open(f"casc_word_mech_T{T}.pkl", "rb"))[word]
VX = {"F10m1": (1, 0, -1), "B0m2": (-1, 0, -2), "F11m1": (1, 1, -1), "F100": (1, 0, 0), "Bm1m2": (-1, -1, -2)}
def groups(word):
    lets = word.split(); di = lets.index("d") if "d" in lets else 0; tl = [x for x in lets if x != "d"]; bt = di
    sp_t = {}
    for v in M["target"]:
        if v[0] != "u": sp_t.setdefault(v[1], []).append(v)
    if bt == 0:   # starts with d: X0 first, then (KX0, KX1), KX2, ..., KX_{T-1}, PX_{T-1}
        G = [[("X", 0, 1)], [("KX", 0, 1)] + sp_t[1]] + [sp_t[t] for t in range(2, T - 1)] + [[("KX", T - 1, 1)], [("PX", T - 1, 1)]]
        return G
    Xs = [v for v in sp_t[bt] if v[0] == "X"][0]
    G = [[Xs, ("u", "E1")]]
    for t in range(bt + 1, T - 1): G.append(sp_t[t])
    if bt == T - 1: G.append([("PX", T - 1, 1)])
    else: G += [[("KX", T - 1, 1)], [("PX", T - 1, 1)]]
    lead = 0
    while lead + 1 < bt and tl[lead] == "f": lead += 1           # tiers 1..lead are a leading f block (not the X tier)
    G.append([("PX", 0, 1)] + [v for t in range(1, lead + 1) for v in sp_t[t]])
    for t in range(lead + 1, bt): G.append(sp_t[t])
    return G
G = groups(word); NG = len(G)
wt = {v: NG - 2 * i for i, g in enumerate(G) for v in g}; other = -NG
assert set(wt) == set(M["target"]), (set(wt) ^ set(M["target"]))
net = network(ns, ["P"] * T); X = net["X"]; kin = net["kin"]
def name(v):
    if v[0] == "u": return f"u_{v[1]}"
    i = M["asg"][v]; i = {"top": ns[v[1]] - 1, "N": ns[v[1]]}.get(i, i); t = v[1]
    if v[0] == "X": return X[t][i]
    if v[0] == "KX": return f"{kin[t]}:{X[t][i]}"
    return f"P:{X[t][i + 1]}"
wn = {name(v): x for v, x in wt.items()}
combo = [VX[M["kinds"][t]] for t in range(T) for _ in range(ns[t])]
f, b = rates(net, combo, mp.mpf("1e-8")); enz = ["E1", "P"] + [X[t][-1] for t in range(T - 1)]
nsym = sp.symbols(f"n0:{T}"); Kv = sp.sympify(M["K"], locals={f"n{i}": nsym[i] for i in range(T)}).subs(dict(zip(nsym, ns)))
print(f"{word} at {ns}: K = {Kv}; weights", {wn_: x for wn_, x in wn.items()}, "other", other, flush=True)
for r in RS:
    Wv = mp.mpf(str(sp.N(Kv, 80))) * mp.mpf(r)
    base = {s: mp.e ** (tau * mp.mpf(wn.get(s, other)) / abs(other)) for s in net["sp"]}
    uval = {E: mp.e ** (tau * mp.mpf(wn.get(f"u_{E}", other)) / abs(other)) for E in enz}
    x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, f, b, x)
    print(f"   W = {mp.nstr(Wv, 8)} (max loading {mp.nstr(max(loads.values()), 6)}): stable sign {sgn}; top eigenvalue {mp.nstr(mp.re(top), 5)}", flush=True)
