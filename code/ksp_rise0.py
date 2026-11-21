"""Class (i): closed words that rise at tier 0 (two-variable first letter -> level 2, then single-variable level-2 letters on
tiers 1..L-1, then a last generator into level 2).  A RELAXATION by row intervals, as in Proposition 155:
the first letter v0 is carried forward row by row.  KU and PU keep their leads (Lemma 110); their kp coordinates are tracked
as exact intervals of reachable values.  KP states are tracked per (source, sign) as intervals of kp, with leads fixed by the
source: the start's own KP lead, the KU lead (entered by FC) or minus the PU lead (entered by C1).  The value against each
last generator is bounded below by the sum of the three row minima.  A nonnegative bound at W = W* is what a proof in the
style of Proposition 155 needs; the exact class minimum (enumeration) is printed for comparison when T <= 6.
Usage: ksp_rise0.py n0,..,nL [...]   (env F = W/W*; START=open: three-variable open starts at W = F*W*(1, n0..nL))"""
import sys, os, numpy as np
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A, B = M.A, M.B
sys.argv = _A

def kinds(nv, Wv):
    out = []
    for e in B.MID22:
        m = A.mat(e, nv, Wv)
        g, a, b = m[2, 2], -m[1, 2], m[0, 2]
        assert abs(m[5, 5] - g) < 1e-9 and abs(-m[4, 5] - a) < 1e-9 and abs(m[3, 5] - b) < 1e-9
        c0 = abs(m[8, 8]) > 0 and abs(m[6, 6] + 1) < 1e-9
        fc = np.abs(m[0:3, 6:9]).max() > 0
        c1 = np.abs(m[3:6, 6:9]).max() > 0
        out.append((g, a, b, c0, fc, c1, m))
    return out

def bound(ns, Wv, v0):
    L = len(ns) - 1
    kU, kP, l0 = v0[0:2].copy(), v0[3:5].copy(), v0[6:8].copy()
    IU = [v0[2], v0[2]]; IP = [v0[5], v0[5]]
    KP = {}                                   # key -> (lead vector, [lo, hi])
    if np.any(v0[6:9]): KP[("start", 1)] = (l0, [v0[8], v0[8]])
    zero_possible = not np.any(v0[6:9])
    for t in range(1, L):
        nKP = {}; zp = False
        def put(key, lead, lo, hi):
            if key in nKP: o = nKP[key][1]; nKP[key] = (lead, [min(o[0], lo), max(o[1], hi)])
            else: nKP[key] = (lead, [lo, hi])
        nIU = [np.inf, -np.inf]; nIP = [np.inf, -np.inf]
        for g, a, b, c0, fc, c1, m in kinds(ns[t], Wv):
            for I, k, NI in ((IU, kU, nIU), (IP, kP, nIP)):
                off = b * k[0] - a * k[1]
                vals = (g * I[0] + off, g * I[1] + off)
                NI[0] = min(NI[0], *vals); NI[1] = max(NI[1], *vals)
            if fc:
                off = b * kU[0] - a * kU[1]; vals = [g * IU[0] + off + Wv * kU[0], g * IU[1] + off + Wv * kU[0]]
                put(("KU", 1), kU, min(vals), max(vals))
            elif c1:
                off = b * kP[0] - a * kP[1]; vals = [-(g * IP[0] + off) + Wv * kP[1], -(g * IP[1] + off) + Wv * kP[1]]
                put(("PU", -1), -kP, min(vals), max(vals))
            elif c0:
                for (src, sg), (lead, I) in KP.items():
                    off = b * lead[0] - a * lead[1]
                    vals = [(Wv - g) * I[0] - off, (Wv - g) * I[1] - off]
                    put((src, -sg), -lead, min(vals), max(vals))
                if zero_possible: zp = True
            else:
                zp = True                      # X kills KP
        IU, IP, KP, zero_possible = nIU, nIP, nKP, zp
    # pair with the last generators: KU and PU jointly through the common ratio Y (Lemma 110), exact support function
    perpU = np.array([-kU[1], kU[0]]); perpP = np.array([-kP[1], kP[0]])
    Mx = np.array([perpU, perpP]); rhs = np.array([v0[2], v0[5]])
    Y0 = np.linalg.lstsq(Mx, rhs, rcond=None)[0]
    def h(u):
        a_, b_ = u @ Y0, -u @ Y0
        for t in range(1, L):
            na, nb = -np.inf, -np.inf
            for g, a, b, c0, fc, c1, m in kinds(ns[t], Wv):
                vu = a * u[0] + b * u[1]
                na = max(na, (g * a_ if g >= 0 else -g * b_) + vu)
                nb = max(nb, (g * b_ if g >= 0 else -g * a_) - vu)
            a_, b_ = na, nb
        return a_
    gens = []
    for ents in B.GEN2F:
        v = np.zeros(9)
        for j, f in ents: v[j] = f(ns[L], Wv)
        gens.append(v)
    worst = np.inf
    for g in gens:
        wdir = g[2] * perpU + g[5] * perpP
        val = kU @ g[0:2] + kP @ g[3:5] - (h(-wdir) if np.any(wdir) else 0.0)
        kpmin = 0.0 if zero_possible or not KP else np.inf
        for (src, sg), (lead, I) in KP.items():
            kpmin = min(kpmin, lead @ g[6:8] + min(I[0] * g[8], I[1] * g[8]))
        val += kpmin
        scale = np.abs(v0).sum() * np.abs(g).sum()
        worst = min(worst, val / scale if scale else 0.0)
    return worst

if __name__ == "__main__":
    f = float(os.environ.get("F", "1"))
    for s in sys.argv[1:]:
        ns = [int(x) for x in s.split(",")]
        typ = os.environ.get("START", "closed")
        Wv = (M.wclosed([1] + ns) if typ == "open" else M.wclosed(ns)) * f   # open start: threshold of Proposition 151
        starts = [A.mat(e, ns[0], Wv, 1, 9)[0] for e in M.START[typ][1]]
        r = min(bound(ns, Wv, v0) for v0 in starts)
        print(f"n = {ns}, W = {Wv:.2f}: relaxed min (normalized) = {r:+.3e}", flush=True)
