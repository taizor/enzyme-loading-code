"""True-Jacobian checks for the 4-tier mechanisms (casc_T4_unsafe_proof.M4).  Usage: casc_state_check4.py mech ns W [tau eps]"""
import sys, mpmath as mp
from casc_pos import network
from casc_state_check import rates, jac_sign, build_x
from casc_T4_unsafe_proof import M4
mp.mp.dps = int(sys.argv[6]) if len(sys.argv) > 6 else 300
VXV = {"F10m1": (1, 0, -1), "B0m2": (-1, 0, -2), "F11m1": (1, 1, -1), "F100": (1, 0, 0), "Bm1m2": (-1, -1, -2)}
mech = sys.argv[1]; ns = [int(v) for v in sys.argv[2].split(",")]; Wv = mp.mpf(sys.argv[3])
tau = mp.mpf(sys.argv[4]) if len(sys.argv) > 4 else mp.mpf(16); e = mp.mpf(sys.argv[5]) if len(sys.argv) > 5 else mp.mpf("1e-6")
phos = ["P"] * 4; net = network(ns, phos); X = net["X"]; kin = net["kin"]
kinds, spec, other, _ = M4[mech]
def name(s):
    if s[0] == "u": return f"u_{s[1]}"
    kind, t, i = s; n = ns[t]; i = {"top": n - 1, "N": n}.get(i, i)
    if kind == "X": return X[t][i]
    if kind == "KX": return f"{kin[t]}:{X[t][i]}"
    return f"P:{X[t][i + 1]}"
w = {name(s): v for s, v in spec.items()}
combo = [VXV[kinds[t]] for t in range(4) for _ in range(ns[t])]
f, b = rates(net, combo, e)
enz = ["E1", "P"] + [X[t][-1] for t in range(3)]
base = {s: mp.e ** (tau * w.get(s, other) / abs(other)) for s in net["sp"]}
uval = {E: mp.e ** (tau * w.get(f"u_{E}", other) / abs(other)) for E in enz}
x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, f, b, x)
print(f"PPPP {mech} {ns} W = {mp.nstr(Wv, 8)}: max loading {mp.nstr(max(loads.values()), 8)}; stable sign {sgn}; top eigenvalue {mp.nstr(mp.re(top), 6)}", flush=True)
