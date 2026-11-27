"""Size-free mechanism test for one candidate target (used by casc_decoupled_sizefree2.py).
sizefree_target(F, gen, fi, asg_num, ns, kinds, cg, Wst, T, quiet) -> dict or None:
 labels 0 / top / N for the target's indices, symbolic coefficient at the rung vertex = core x (positive for W > 0),
 numeric cross-check at a larger size, integer weights (other species -sc) with no competitor over the generic support."""
import itertools, numpy as np, sympy as sp
from fractions import Fraction
from scipy.optimize import linprog
import casc_newton as CN
W = CN.W
VS = {"f": (1, 0, -1), "f0": (1, 0, 0), "f1": (1, 1, -1), "r": (-1, -1, -2), "b": (-1, 0, -2), "rb": (-1, 0, -1)}
n = None; T = None
def sympos(kinds, t, lab):
    """symbolic (x, KX, PX) of rung index lab ('0', 'top', 'N') on tier t, and kappa_t."""
    i = {"0": 0, "top": n[t] - 1, "N": n[t]}[lab]
    if kinds[t] == "r0":
        if lab == "0": return 0, 0, -2, -n[t]
        return -i, -i - 1, -i - 2, -n[t]
    D, al, be = VS[kinds[t]]; return D * i, D * i + al, D * i + be, D * n[t]

def sym_coef(c, asg, kinds):
    sub = {}
    for s in c.free_symbols - {W}:
        st = str(s)
        if st[0] == "k": t = int(st[1:]); sub[s] = sympos(kinds, t, "0")[3]; continue
        kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; t, lab = map(int, st[1:].split("_"))
        x, p, q, _ = sympos(kinds, t, asg[(kind, t, lab)]); sub[s] = {"X": x, "KX": p, "PX": q}[kind]
    return sp.expand(c.subs(sub))

def pos_for_W(q):
    """True if q(W, n) > 0 for W > 0 and all n >= 1: nonnegative coefficients after n = 1 + m, not identically 0."""
    m = sp.symbols(f"m0:{T}"); e = sp.expand(q.subs({n[t]: 1 + m[t] for t in range(T)}))
    if e == 0: return False
    P = sp.Poly(e, W, *m); cs = P.coeffs()
    return all(c > 0 for c in cs)

def _p(quiet, *a, **k):
    if not quiet: print(*a, **k)
def sizefree_target(F, gen, fi, asg_num, ns, kinds, cg, Wst, T_, quiet=False):
    global n, T
    T = T_; n = sp.symbols(f"n0:{T}", positive=True)
    m, c = F[fi]
    labs = sorted(asg_num, key=str); opts = []
    for vv in labs:
        i = asg_num[vv]; o = []
        if i == 0: o.append("0")
        if i == ns[vv[1]] - 1: o.append("top")
        if vv[0] == "X" and i == ns[vv[1]]: o.append("N")
        opts.append(o)
    if any(not o for o in opts): _p(quiet, "   index in the middle of a tier: no size-free label"); return None
    best = None
    for ch in itertools.product(*opts):
        asg = dict(zip(labs, ch))
        if len({(vv[0], vv[1], a) for vv, a in asg.items()}) < len(labs): continue
        coef = sym_coef(c, asg, kinds); qq, rr = sp.div(sp.Poly(coef, W, *n), sp.Poly(cg, W, *n))
        if rr.is_zero and pos_for_W(qq.as_expr()): best = (asg, sp.factor(qq.as_expr())); break
        if best is None: best = (asg, None, coef)
    if best is None or best[1] is None:
        _p(quiet, f"   symbolic coefficient is not core x positive: {str(sp.factor(best[2]))[:200] if best else '-'}"); return None
    asg, qf = best
    _p(quiet, f"   labels {asg}; coefficient = ({qf}) * core", flush=True)
    # sizes at which the labels are not faithful: two target species of one type labelled 0 and top, or KX at 'top' on r0
    need2 = sorted({vv[1] for vv in asg for ww in asg if vv != ww and (vv[0], vv[1]) == (ww[0], ww[1]) and {asg[vv], asg[ww]} == {"0", "top"}}
                   | {vv[1] for vv in asg if kinds[vv[1]] == "r0" and vv[0] == "KX" and asg[vv] == "top"})
    if need2: _p(quiet, f"   labels faithful only for n_t >= 2 on tiers {need2}", flush=True)
    # independent numeric check of the symbolic coefficient at a larger size
    ns2 = tuple(x + 1 for x in ns); cb2 = []
    for t in range(T):
        k = kinds[t]; cb2 += ([(-1, 0, -2)] + [(-1, -1, -2)] * (ns2[t] - 1)) if k == "r0" else [VS[k]] * ns2[t]
    Wt = 1.7 * Wst; P2 = CN.positions(list(ns2), cb2); sub = {W: Wt}
    for s_ in c.free_symbols - {W}:
        st = str(s_)
        if st[0] == "k": sub[s_] = P2[("kap", int(st[1:]))]; continue
        kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; t_, lab = map(int, st[1:].split("_"))
        sub[s_] = P2[(kind, t_, {"0": 0, "top": ns2[t_] - 1, "N": ns2[t_]}[asg[(kind, t_, lab)]])]
    numv = float(c.subs(sub)); symv = float((qf * cg).subs({W: Wt, **dict(zip(n, ns2))}))
    _p(quiet, f"   check at {ns2}, W = {Wt:.4g}: numeric {numv:+.6g}, symbolic {symv:+.6g}", flush=True)
    # ---- weights over the generic support ----
    slots = [vv if vv[0] == "u" else (vv[0], vv[1], asg[vv]) for vv in sorted(m, key=str)]
    tslots = sorted(set(slots), key=str); si = {s: i for i, s in enumerate(tslots)}
    tvec = np.zeros(len(tslots))
    for s in slots: tvec[si[s]] += 1
    byType = {}
    for s in tslots: byType.setdefault(("u", s[1]) if s[0] == "u" else (s[0], s[1]), []).append(s)
    rows = set(); tkey = tuple(sorted(slots, key=str))
    for pm in gen:
        vs = sorted(set(pm), key=str); mult = [pm.count(x) for x in vs]
        for chs in itertools.product(*[[None] + byType.get(("u", x[1]) if x[0] == "u" else (x[0], x[1]), []) for x in vs]):
            used = [s for s in chs if s is not None]
            if len(used) != len(set(used)): continue
            vec = np.zeros(len(tslots)); oth = 0
            for x, mu, s in zip(vs, mult, chs):
                if s is None: oth += mu
                else: vec[si[s]] += mu
            if oth == 0 and np.array_equal(vec, tvec): continue
            rows.add(tuple(vec) + (oth,))
    rows = [np.array(r) for r in rows]
    # w . tvec - (w . vec - oth) >= delta  ->  -(tvec - vec) . w + delta <= -oth
    A = np.array([np.concatenate([-(tvec - r[:-1]), [1.0]]) for r in rows]); b = np.array([-r[-1] for r in rows])
    cobj = np.zeros(len(tslots) + 1); cobj[-1] = -1
    res = linprog(cobj, A_ub=A, b_ub=b, bounds=[(-4, 4)] * len(tslots) + [(None, 1)], method="highs")
    if res.status != 0 or -res.fun <= 1e-9:
        _p(quiet, f"   LP: no separating weights over the generic support (margin {(-res.fun if res.status == 0 else float('nan')):.3g}, {len(rows)} competitor rows)", flush=True); return None
    wv = res.x[:-1]; ok = None
    for sc in (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 30, 60):
        wi = [Fraction(round(sc * x)) for x in wv]; other = Fraction(-sc)
        wT = sum(wi[i] * int(tvec[i]) for i in range(len(tslots)))
        if all(sum(wi[i] * int(r[i]) for i in range(len(tslots))) + other * int(r[-1]) < wT for r in rows):
            ok = (sc, wi, wT); break
    if ok is None: _p(quiet, f"   LP margin {-res.fun:.3f} but no integer rounding up to scale 60"); return None
    sc, wi, wT = ok
    _p(quiet, f"   SIZE-FREE: weights {dict((str(s), int(x)) for s, x in zip(tslots, wi))}, other {-sc}, w(T) = {int(wT)}; "
          f"{len(rows)} competitor rows, none reaches w(T) (LP margin {-res.fun:.3f})", flush=True)
    return dict(asg=asg, q=qf, weights={str(s): int(x) for s, x in zip(tslots, wi)}, other=-sc, wT=int(wT), rows=len(rows), need2=need2, num=numv, sym=symv)
