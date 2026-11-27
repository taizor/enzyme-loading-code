"""True-Jacobian checks for any mechanism listed in casc_unsafe_proof.py (PPP or PQP) and random safe-side sampling.
Usage: python3 casc_state_check2.py PPP|PQP mech ns W tau eps"""
import sys, math, mpmath as mp
from casc_pos import network
from casc_state_check import rates, jac_sign, build_x
import casc_unsafe_proof as U
mp.mp.dps = 150
VXV = {"F10m1": (1, 0, -1), "B0m2": (-1, 0, -2), "F11m1": (1, 1, -1), "F100": (1, 0, 0), "Bm1m2": (-1, -1, -2), "R0first": None}
case, mech = sys.argv[1], sys.argv[2]; ns = [int(v) for v in sys.argv[3].split(",")]
Wv, tau, e = mp.mpf(sys.argv[4]), mp.mpf(sys.argv[5]), mp.mpf(sys.argv[6])
phos = {"PPP": ["P", "P", "P"], "PQP": ["P", "Q", "P"], "PPQ": ["P", "P", "Q"], "QPP": ["Q", "P", "P"]}[case]
net = network(ns, phos); X = net["X"]; kin = net["kin"]
kinds, spec, other, _ = {"PPP": U.PPP, "PQP": U.PQP, "PPQ": U.PPQ, "QPP": U.QPP}[case][mech]
def name(s):
    if s[0] == "u": return f"u_{s[1]}"
    kind, t, i = s; n = ns[t]; i = {"top": n - 1, "N": n}.get(i, i)
    if kind == "X": return X[t][i]
    if kind == "KX": return f"{kin[t]}:{X[t][i]}"
    return f"{phos[t]}:{X[t][i + 1]}"
w = {name(s): v for s, v in spec.items()}
combo = [((-1, 0, -2) if i == 0 else (-1, -1, -2)) if kinds[t] == "R0first" else VXV[kinds[t]] for t in range(3) for i in range(ns[t])]
f, b = rates(net, combo, e)
enz = ["E1"] + net["P"] + [X[t][-1] for t in range(2)]
base = {s: mp.e ** (tau * w.get(s, other)) for s in net["sp"]}
uval = {E: mp.e ** (tau * w.get(f"u_{E}", other)) for E in enz}
x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, f, b, x)
print(f"{case} {mech} {ns} W = {mp.nstr(Wv, 8)}: max loading {mp.nstr(max(loads.values()), 8)}; stable sign {sgn}; top eigenvalue {mp.nstr(mp.re(top), 6)}")
