"""True-Jacobian check of the size-free mechanisms found by casc_decoupled_sizefree2.py: at the unique-max size, rates near
the rung vertex, concentrations exp(tau * weight) (target species: the integer weights, every other species and free-enzyme
part: 'other'), free enzymes x_E = u_E + W * (bound).  Sign at 0.999 W* (expect wrong, -1) and 1.001 W* (expect stable, +1).
Usage: casc_decoupled_jac.py phos sizefree2.log [tau] [dps]"""
import sys, re, ast, mpmath as mp, sympy as sp
from casc_pos import network
from casc_state_check import rates, jac_sign, build_x
PH = sys.argv[1].split(","); LOG = sys.argv[2]; tau = mp.mpf(sys.argv[3]) if len(sys.argv) > 3 else mp.mpf(40)
mp.mp.dps = int(sys.argv[4]) if len(sys.argv) > 4 else 300
T = len(PH); n = sp.symbols(f"n0:{T}"); Ws = sp.Symbol("W"); loc = {f"n{i}": n[i] for i in range(T)}; loc["W"] = Ws
VS = {"f": (1, 0, -1), "f0": (1, 0, 0), "f1": (1, 1, -1), "r": (-1, -1, -2), "b": (-1, 0, -2), "rb": (-1, 0, -1)}
txt = open(LOG).read().split("\n[")[1:]
for blk in txt:
    core = re.search(r"\] core (.*); unique-max size \(([\d, ]+)\)", blk); kinds = re.search(r"kinds (\(.*?\)), W\* =", blk)
    wts = re.search(r"SIZE-FREE: weights (\{.*?\}), other (-?\d+)", blk)
    if not (core and kinds and wts): print("skip block"); continue
    cg = sp.sympify(core.group(1), locals=loc); ns = tuple(int(x) for x in core.group(2).split(","))
    kinds = ast.literal_eval(kinds.group(1)); w = {ast.literal_eval(k): v for k, v in ast.literal_eval(wts.group(1)).items()}; other = int(wts.group(2))
    p = sp.Poly(cg.subs(dict(zip(n, ns))), Ws); Wst = max(sp.re(r) for r in p.nroots(n=60) if abs(sp.im(r)) < 1e-30)
    net = network(list(ns), PH); X = net["X"]; kin = net["kin"]
    def name(s):
        if s[0] == "u": return f"u_{s[1]}"
        kind, t, lab = s; i = {"0": 0, "top": ns[t] - 1, "N": ns[t]}[lab]
        if kind == "X": return X[t][i]
        if kind == "KX": return f"{kin[t]}:{X[t][i]}"
        return f"{PH[t]}:{X[t][i + 1]}"
    wn = {name(s): v for s, v in w.items()}
    combo = []
    for t in range(T):
        combo += ([(-1, 0, -2)] + [(-1, -1, -2)] * (ns[t] - 1)) if kinds[t] == "r0" else [VS[kinds[t]]] * ns[t]
    fr, br = rates(net, combo, mp.mpf("1e-8")); enz = ["E1"] + net["P"] + [X[t][-1] for t in range(T - 1)]
    out = []
    for rr in ("0.999", "1.001"):
        Wv = mp.mpf(str(Wst)) * mp.mpf(rr)
        base = {s: mp.e ** (tau * wn.get(s, other)) for s in net["sp"]}
        uval = {E: mp.e ** (tau * wn.get(f"u_{E}", other)) for E in enz}
        x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, fr, br, x)
        out.append((rr, sgn, max(loads.values())))
    ok = out[0][1] == -1 and out[1][1] == 1
    print(f"{str(cg)[:70]:70s} {ns} W* = {float(Wst):.6g}: " + "; ".join(f"{rr} W*: sign {s:+d} (max loading {mp.nstr(l, 5)})" for rr, s, l in out)
          + ("  OK" if ok else "  CHECK"), flush=True)
