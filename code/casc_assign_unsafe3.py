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
m_ = sp.symbols(f"m0:{T}")
def poscoef(h):
    h = sp.expand(h.subs({n[i]: 1 + m_[i] for i in range(T)}))
    return h != 0 and all(c_ > 0 for c_ in sp.Poly(h, W, *m_).coeffs())
FAST = [False]
def opts(v):
    if v[1] == T - 1 and v[0] == "X": return [0, "N"]
    if FAST[0] is True and 0 < v[1] < T - 1: return [0]
    return [0, "top"]
def candidates(cg, cgf, ids, ROOTS=None):
    for i0 in ids:
        m, c = F[i0]
        labs = sorted({v for v in m if v[0] != "u"}, key=str); syms = sorted([x for x in c.free_symbols if x != W], key=str); f = sp.lambdify([W] + syms, c)
        for idxs in itertools.product(*[opts(v) for v in labs]):
            asg = dict(zip(labs, idxs))
            if len({(v[0], v[1], idxv((9,) * T, v[1], i)) for v, i in asg.items()}) < len(labs): continue
            for kinds in itertools.product(list(VX) if FAST[0] else KINDS, repeat=T):
                try:
                    z = [numval(f, syms, asg, kinds, ns, W0) for ns, W0 in ROOTS]
                    r = [numval(f, syms, asg, kinds, ns, Wv) / cgf(Wv, *ns) for ns, Wv in PTS]
                except ZeroDivisionError: continue
                if max(abs(v) for v in z) < 1e-7 and min(r) > 1e-9:
                    val = sp.expand(U.coef_at(c, asg, U.posf_of(kinds))); q, rem = sp.div(val, cg, W)
                    if sp.expand(rem) == 0 and poscoef(q): yield m, c, kinds, asg, sp.factor(q)
groups = {}
for k, pts in crit.items():
    g = sp.expand(sp.sympify(k, locals=loc)); groups.setdefault(core_of(g), []).append((k, pts))
for cg, members in groups.items():
    members.sort(key=lambda kp: -len(kp[1])); ids = [i for k, _ in members for i in V[k]]
    if len(sys.argv) > 7 and sp.Poly(cg, W).degree() == int(sys.argv[7]):
        XT = int(sys.argv[8]) if len(sys.argv) > 8 else None; CORESEL = sys.argv[9] if len(sys.argv) > 9 else None
        if CORESEL is not None and sp.expand(cg - sp.sympify(CORESEL, locals=loc)) != 0: continue
        ids = [i for i, (mm, cc) in enumerate(F) if len(set(mm)) == len(mm) and all(sum(1 for v in mm if v[0] != 'u' and v[1] == tt) == 1 for tt in range(1, T - 1)) and (XT is None or any(v[0] == 'X' and v[1] == XT for v in mm))]
        if len(sys.argv) > 10:
            req = [tuple(x.split(':')) for x in sys.argv[10].split(',')]   # e.g. u:E1,X:1,PX:1,PX:0
            ids = [i for i, (mm, cc) in enumerate(F) if len(set(mm)) == len(mm) and all(any((v[0] == a and str(v[1]) == b) for v in mm) for a, b in req)]
            FAST[0] = 'kinds'
        FAST[0] = True; print('   widened to', len(ids), 'chain formulas', flush=True)
    elif len(sys.argv) > 7: continue
    allpts = [p for _, pts in members for p in pts]; ns = sorted(allpts, key=lambda s: (sum(s), s))[0]
    cgf = sp.lambdify([W] + list(n), cg)
    ROOTS = []
    for ns_, _ in PTS[::2]:
        rts = [complex(r_) for r_ in sp.Poly(cg.subs(dict(zip(n, ns_))), W).nroots()]
        ROOTS += [(ns_, max(r_.real for r_ in rts if abs(r_.imag) < 1e-9))]
    print(f"core {str(sp.factor(cg))[:120]}  ({len(ids)} formulas)", flush=True)
    gs = sp.Poly(cg.subs(dict(zip(n, ns))), W); Wst = max(float(sp.re(r)) for r in gs.nroots() if abs(sp.im(r)) < 1e-12)
    ok = False; tries = 0
    for m, c, kinds, asg, q in candidates(cg, cgf, ids, ROOTS):
        tries += 1
        if tries > 40: break
        combo = [(VX[kinds[t]] if kinds[t] != "R0first" else ((-1, 0, -2) if i == 0 else (-1, -1, -2))) for t in range(T) for i in range(ns[t])]
        tgt = tuple(sorted([((v[0], v[1], idxv(ns, v[1], asg[v])) if v[0] != "u" else v) for v in m], key=str))
        sup = support(list(ns), F, combo, 0.999 * Wst, T)
        if tgt not in sup: continue
        delta, w = newton(sup, tgt)
        if delta < 1e-6: continue
        net = network(list(ns), PH); X = net["X"]; kin = net["kin"]
        def name(v):
            if v[0] == "u": return f"u_{v[1]}"
            kind, t, i = v
            if kind == "X": return X[t][i]
            if kind == "KX": return f"{kin[t]}:{X[t][i]}"
            return f"{PH[t]}:{X[t][i + 1]}"
        wn = {name(v): x for v, x in w.items()}
        fr, br = rates(net, combo, mp.mpf("1e-8")); enz = ["E1"] + sorted(set(PH)) + [X[t][-1] for t in range(T - 1)]
        sg = []
        for rr in ("0.999", "1.001"):
            Wv = mp.mpf(Wst) * mp.mpf(rr)
            base = {s: mp.e ** (tau * mp.mpf(wn.get(s, -1))) for s in net["sp"]}
            uval = {E: mp.e ** (tau * mp.mpf(wn.get(f"u_{E}", -1))) for E in enz}
            x, loads = build_x(net, Wv, base, uval); sgn, top = jac_sign(net, fr, br, x); sg.append(sgn)
        print(f"   target {sorted(m, key=str)}\n   kinds {kinds}, indices {asg}, coefficient = ({q}) * core\n   size {ns}, W* = {Wst:.6g}: LP margin {delta:.4f}; stable sign at 0.999 W*: {sg[0]}, at 1.001 W*: {sg[1]}", flush=True)
        if sg == [-1, 1]:
            ok = True; MECHS[str(cg)] = dict(target=m, kinds=kinds, asg=asg, ns=ns, w=w); break
    print("   MECHANISM CONFIRMED" if ok else f"   no confirmed mechanism ({tries} candidates)", flush=True)
pickle.dump(MECHS, open(sys.argv[3].replace(".pkl", "_mechs.pkl"), "wb"))
