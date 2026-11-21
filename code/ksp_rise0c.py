"""Class (i) and the open three-variable start, with the rows coupled through the state of the KP row.
As ksp_rise0.py, but every word is assigned a STATE: 'dead' (KP row zero) or the source of its KP row (the start's own KP row,
an FC entry from KU, a C1 entry from PU) with the current sign.  For each state we keep, separately,
 - the support function of the common ratio Y (Lemma 110) in every direction needed at the end (+-w_g for the 33 last
   generators, +-perp of the KU and PU leads), by the exact two-term recursion over the 24 level-2 maps;
 - the interval of the kp coordinate of the KP row.
The bound is min over states of [lead terms + min_Y Y.w_g + min KP term]; only the KP interval and Y are decoupled inside a
state.  Usage: ksp_rise0c.py n0,..,nL [...]   (env F = W/W*; START=open uses W = F*W*(1, n0..nL))."""
import sys, os, numpy as np
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
from ksp_rise0 import kinds
A, B = M.A, M.B
sys.argv = _A

def bound(ns, Wv, v0, detail=False):
    L = len(ns) - 1
    kU, kP = v0[0:2].copy(), v0[3:5].copy()
    pU, pP = np.array([-kU[1], kU[0]]), np.array([-kP[1], kP[0]])
    Y0 = np.linalg.lstsq(np.array([pU, pP]), np.array([v0[2], v0[5]]), rcond=None)[0]
    gens = []
    for ents in B.GEN2F:
        v = np.zeros(9)
        for j, f in ents: v[j] = f(ns[L], Wv)
        gens.append(v)
    dirs = [pU, pP] + [g[2] * pU + g[5] * pP for g in gens]
    D = np.array([d for d in dirs] + [-d for d in dirs])             # directions u; index of -u is i +- len(dirs)
    nd = len(dirs)
    neg = np.r_[np.arange(nd, 2 * nd), np.arange(0, nd)]
    H0 = D @ Y0
    st = {}                                                          # state -> (H array, lead or None, [lo, hi])
    if np.any(v0[6:9]): st[("start", 1)] = (H0.copy(), v0[6:8].copy(), [v0[8], v0[8]])
    else: st["dead"] = (H0.copy(), None, None)
    for t in range(1, L):
        new = {}
        def merge(key, H, lead, I):
            if key in new:
                Ho, lo_, Io = new[key]
                Io = None if Io is None else [min(Io[0], I[0]), max(Io[1], I[1])]
                new[key] = (np.maximum(Ho, H), lo_, Io)
            else: new[key] = (H, lead, None if I is None else list(I))
        for g, a, b, c0, fc, c1, m in kinds(ns[t], Wv):
            off = D @ np.array([a, b])
            for key, (H, lead, I) in st.items():
                Hn = (g * H if g >= 0 else -g * H[neg]) + off
                if fc or c1:
                    ld = kU if fc else -kP
                    perp = pU if fc else pP
                    # z' range from the support of the new Y in the directions +-perp (indices 0/1 and nd, nd+1)
                    i0 = 0 if fc else 1
                    zmax, zmin = Hn[i0], -Hn[i0 + nd]
                    lead_scale_dir = kU[0] if fc else kP[1]
                    if fc: vals = [zmin + Wv * kU[0], zmax + Wv * kU[0]]
                    else: vals = [-zmax + Wv * kP[1], -zmin + Wv * kP[1]]
                    merge(("KU" if fc else "PU", 1 if fc else -1), Hn, ld, [min(vals), max(vals)])
                elif c0:
                    if key == "dead": merge("dead", Hn, None, None)
                    else:
                        lo2 = [(Wv - g) * x - (b * lead[0] - a * lead[1]) for x in I]
                        merge((key[0], -key[1]), Hn, -lead, [min(lo2), max(lo2)])
                else:
                    merge("dead", Hn, None, None)
        st = new
    worst = np.inf; arg = None
    for gi, g in enumerate(gens):
        base = kU @ g[0:2] + kP @ g[3:5]
        w = g[2] * pU + g[5] * pP
        scale = np.abs(v0).sum() * np.abs(g).sum()
        for key, (H, lead, I) in st.items():
            val = base - (H[2 + gi + nd] if np.any(w) else 0.0)     # min_Y Y.w = -h(-w)
            if lead is not None:
                val += lead @ g[6:8] + min(I[0] * g[8], I[1] * g[8])
            r = val / scale if scale else 0.0
            if r < worst: worst, arg = r, (gi, key)
    return (worst, arg) if detail else worst

if __name__ == "__main__":
    f = float(os.environ.get("F", "1")); typ = os.environ.get("START", "closed")
    for s in sys.argv[1:]:
        ns = [int(x) for x in s.split(",")]
        Wv = (M.wclosed([1] + ns) if typ == "open" else M.wclosed(ns)) * f
        starts = [A.mat(e, ns[0], Wv, 1, 9)[0] for e in M.START[typ][1]]
        res = [bound(ns, Wv, v0, True) for v0 in starts]
        k = int(np.argmin([r[0] for r in res]))
        print(f"n = {ns}, W = {Wv:.2f}: coupled bound min = {res[k][0]:+.3e} (start {k}, gen/state {res[k][1]})", flush=True)
