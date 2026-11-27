"""Unsafe side for an arbitrary phosphatase assignment, per critical value g of a hull scan:
 1. mechanism: the target monomial (the formula behind g), rung kinds per tier and species indices such that the target's
    coefficient at the rung vertex is a positive multiple of g (numeric search over kinds x indices, symbolic confirmation);
 2. at a size where g is the unique maximum: support of all monomials at W = 0.999 W*, Newton LP -> margin and weights;
 3. true Jacobian (mpmath, 300 digits) with base concentrations e^{tau w}: sign at 0.999 W* and 1.001 W*.
Usage: casc_assign_unsafe.py T phos formulas.pkl hullV.pkl scan.pkl [tau]"""
import sys, itertools, pickle, numpy as np, sympy as sp, mpmath as mp
import casc_unsafe_proof as U
from casc_hull import load, W
from casc_newton import support, newton
from casc_pos import network
from casc_state_check import rates, jac_sign, build_x
mp.mp.dps = 300
T = int(sys.argv[1]); PH = sys.argv[2].split(","); d, _, F, sig = load(sys.argv[3]); V = pickle.load(open(sys.argv[4], "rb"))
crit = pickle.load(open(sys.argv[5], "rb"))["crit"]; tau = mp.mpf(sys.argv[6]) if len(sys.argv) > 6 else mp.mpf(100)
n = sp.symbols(f"n0:{T}", positive=True); U.NS[0] = n; loc = {f"n{i}": n[i] for i in range(T)}; loc["W"] = W
VX = {"F10m1": (1, 0, -1), "B0m2": (-1, 0, -2), "F11m1": (1, 1, -1), "F100": (1, 0, 0), "Bm1m2": (-1, -1, -2)}
def pos(kinds, ns, t, i):
    if kinds[t] == "R0first": return -i, (0 if i == 0 else -i - 1), -i - 2, -ns[t]
    D, al, be = VX[kinds[t]]; x = D * i; return x, x + al, x + be, D * ns[t]
KINDS = list(VX) + ["R0first"]
def idxv(ns, t, i): return {"top": ns[t] - 1, "N": ns[t]}.get(i, i)
def numval(f, syms, asg, kinds, ns, Wv):
    vals = []
    for s in syms:
        st = str(s)
        if st[0] == "k": vals.append(pos(kinds, ns, int(st[1:]), 0)[3]); continue
        kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; t, lab = map(int, st[1:].split("_"))
        x, p, q, _ = pos(kinds, ns, t, idxv(ns, t, asg[(kind, t, lab)])); vals.append({"X": x, "KX": p, "PX": q}[kind])
    return f(Wv, *vals)
PTS = [((2, 3, 2, 3, 2, 3)[:T], 7.3), ((2, 3, 2, 3, 2, 3)[:T], 11.9), ((3, 2, 4, 2, 3, 2)[:T], 5.1), ((3, 2, 4, 2, 3, 2)[:T], 13.7)]
MECHS = {}; DONE = set()
def core_of(g):
    _, fl = sp.factor_list(g); out = 1
    for f_, e_ in fl:
        if not f_.has(W): continue
        P_ = sp.Poly(f_, W); cs = P_.all_coeffs()
        if cs[0].could_extract_minus_sign(): cs = [-x for x in cs]
        if all(all(y > 0 for y in sp.Poly(sp.expand(x), *n).coeffs()) for x in cs if x != 0): continue
        out *= f_
    return sp.expand(out if sp.Poly(out, W).LC().could_extract_minus_sign() is False else -out)
for k, pts in sorted(crit.items(), key=lambda kv: -len(kv[1])):
    g = sp.expand(sp.sympify(k, locals=loc)); i0 = V[k][0]; m, c = F[i0]
    cg = core_of(g)
    if cg in DONE: continue
    labs = sorted({v for v in m if v[0] != "u"}, key=str); syms = sorted([x for x in c.free_symbols if x != W], key=str); f = sp.lambdify([W] + syms, c)
    gf = sp.lambdify([W] + list(n), g)
    def opts(v):
        if v[1] == T - 1 and v[0] == "X": return [0, "N"]
        return [0, "top"]
    hit = None
    for idxs in itertools.product(*[opts(v) for v in labs]):
        asg = dict(zip(labs, idxs))
        if len({(v[0], v[1], idxv((9,) * T, v[1], i)) for v, i in asg.items()}) < len(labs): continue
        for kinds in itertools.product(KINDS, repeat=T):
            try: r = [numval(f, syms, asg, kinds, ns, Wv) / gf(Wv, *ns) for ns, Wv in PTS]
            except ZeroDivisionError: continue
            if r[0] > 1e-9 and abs(r[0] - r[1]) < 1e-9 * r[0] and r[2] > 1e-9 and abs(r[2] - r[3]) < 1e-9 * r[2]:
                val = U.coef_at(c, asg, U.posf_of(kinds)); ratio = sp.factor(sp.cancel(val / g))
                if not ratio.has(W) and ratio.is_positive is not False: hit = (kinds, asg, ratio); break
        if hit: break
    print(f"form {str(sp.factor(g))[:110]}", flush=True)
    if not hit: print("   NO MECHANISM FOUND (another value with the same core may have one)"); continue
    DONE.add(cg)
    kinds, asg, ratio = hit
    print(f"   target {[v for v in sorted(m, key=str)]}\n   kinds {kinds}, indices {asg}, coefficient = ({ratio}) * g", flush=True)
    ns = sorted(pts, key=lambda s: (sum(s), s))[0]
    gs = sp.Poly(g.subs(dict(zip(n, ns))), W); Wst = max(float(r) for r in sp.Poly(gs).nroots() if abs(sp.im(r)) < 1e-12)
    combo = [(VX[kinds[t]] if kinds[t] != "R0first" else ((-1, 0, -2) if i == 0 else (-1, -1, -2))) for t in range(T) for i in range(ns[t])]
    sup = support(list(ns), F, combo, 0.999 * Wst, T)
    tgt = tuple(sorted([((v[0], v[1], idxv(ns, v[1], asg[v])) if v[0] != "u" else v) for v in m], key=str))
    if tgt not in sup: print(f"   size {ns}: target not in support"); continue
    delta, w = newton(sup, tgt)
    print(f"   size {ns}, W* = {Wst:.6g}: |support| {len(sup)}, target coef at 0.999 W* = {sup[tgt]:+.4g}, LP margin {delta:.4f}; weights != -1: { {kk: round(v, 3) for kk, v in w.items() if abs(v + 1) > 1e-6} }", flush=True)
    MECHS[k] = dict(target=m, kinds=kinds, asg=asg, ns=ns, w=w)
    net = network(list(ns), PH); X = net["X"]; kin = net["kin"]
    def name(v):
        if v[0] == "u": return f"u_{v[1]}"
        kind, t, i = v
        if kind == "X": return X[t][i]
        if kind == "KX": return f"{kin[t]}:{X[t][i]}"
        return f"{PH[t]}:{X[t][i + 1]}"
    wn = {name(v): x for v, x in w.items()}
    fr, br = rates(net, combo, mp.mpf("1e-8")); enz = ["E1"] + sorted(set(PH)) + [X[t][-1] for t in range(T - 1)]
    for rr in ("0.999", "1.001"):
        Wv = mp.mpf(Wst) * mp.mpf(rr)
        base = {s: mp.e ** (tau * mp.mpf(wn.get(s, -1))) for s in net["sp"]}
        uval = {E: mp.e ** (tau * mp.mpf(wn.get(f"u_{E}", -1))) for E in enz}
        x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, fr, br, x)
        print(f"   W = {rr} W*: max loading {mp.nstr(max(loads.values()), 6)}, stable sign {sgn}", flush=True)
pickle.dump(MECHS, open(sys.argv[3].replace(".pkl", "_mechs.pkl"), "wb"))
