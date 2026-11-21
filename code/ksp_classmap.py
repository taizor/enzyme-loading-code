"""Class map of the connected words of Proposition 73 (closed start and open start), by the level pattern.
Full backward enumeration with generator letters (Lemma 70, Lemma 79 at the last tier), bitwise duplicate removal only
(ksp_mitm.norm), no cone pruning.  Each right vector carries a tag (rises, bounces, tier of the rise if exactly one rise
and no bounce).  A START letter that lands at level 2 counts as a rise at tier 0 for the closed start; for the open start a
three-variable start is its own type ('open2').
For each class the minimum of v.r / (|v||r|) is reported on a grid of W = f W* (W* of the CLOSED path, rule forms).
The class threshold ratio lies between the largest f with a negative value and the next grid point.
Usage: ksp_classmap.py n0,n1,...,nL [f1,f2,...]"""
import sys, time, numpy as np
_argv = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A, B = M.A, M.B
sys.argv = _argv
TOLR = 1e-9

def cap(tag):
    r, b, j = tag
    return (min(r, 2), min(b, 1), j if (r == 1 and b == 0) else -1)

def enum(ns, Wv):
    L = len(ns) - 1
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, f in ents: c1[k, j] = f(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    R1 = {(0, 0, -1): M.norm(c1)}; R2 = {(0, 0, -1): M.norm(c2)}
    for t in range(L - 1, 0, -1):
        n1, n2 = {}, {}
        def add(d, tag, parts):
            parts = [p for p in parts if len(p)]
            if parts: d.setdefault(cap(tag), []).extend(parts)
        for tag, R in R1.items():
            add(n1, tag, M.bk(M.MID11, ns[t], Wv, R))
            r, b, j = tag; add(n2, (r, b + 1, j), M.bk(M.EMPTY, ns[t], Wv, R))
        for tag, R in R2.items():
            add(n2, tag, M.bk(B.MID22, ns[t], Wv, R))
            r, b, j = tag; add(n1, (r + 1, b, t), M.bk(B.MID12, ns[t], Wv, R))
        R1 = {k: M.norm(np.vstack(v)) for k, v in n1.items()}; R2 = {k: M.norm(np.vstack(v)) for k, v in n2.items()}
    out = {}
    def pair(V, R):
        if not len(V) or not len(R): return np.inf
        P = V @ R.T; Q = np.abs(V) @ np.abs(R).T; Q[Q == 0] = 1.0; return (P / Q).min()
    for typ in ("closed", "open"):
        s1, s2 = M.START[typ]
        V1 = M.stack([A.mat(e, ns[0], Wv, 1, 9) for e in s1]); V2 = M.stack([A.mat(e, ns[0], Wv, 1, 9) for e in s2])
        for tag, R in R1.items():
            name = (typ if typ == "closed" else "open1",) + cap(tag)
            out[name] = min(out.get(name, np.inf), pair(V1, R))
        for tag, R in R2.items():
            r, b, j = tag
            name = ("closed",) + cap((r + 1, b, 0)) if typ == "closed" else ("open2",) + cap(tag)
            out[name] = min(out.get(name, np.inf), pair(V2, R))
    return out

def enum_mitm(ns, Wv):
    """Same classes by meet in the middle (left tiers 0..c, right tiers c+1..L), as ksp_mitm.min_value."""
    L = len(ns) - 1; c = min(L - 1, L // 2)
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, f in ents: c1[k, j] = f(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    R1 = {(0, 0, -1): M.norm(c1)}; R2 = {(0, 0, -1): M.norm(c2)}
    def add(d, tag, parts):
        parts = [p for p in parts if len(p)]
        if parts: d.setdefault(cap(tag), []).extend(parts)
    for t in range(L - 1, c, -1):
        n1, n2 = {}, {}
        for tag, R in R1.items():
            add(n1, tag, M.bk(M.MID11, ns[t], Wv, R)); r, b, j = tag; add(n2, (r, b + 1, j), M.bk(M.EMPTY, ns[t], Wv, R))
        for tag, R in R2.items():
            add(n2, tag, M.bk(B.MID22, ns[t], Wv, R)); r, b, j = tag; add(n1, (r + 1, b, t), M.bk(B.MID12, ns[t], Wv, R))
        R1 = {k: M.norm(np.vstack(v)) for k, v in n1.items()}; R2 = {k: M.norm(np.vstack(v)) for k, v in n2.items()}
    out = {}
    def pair(V, R):
        best = np.inf; RT = np.ascontiguousarray(R.T); RA = np.abs(RT); step = max(1, int(2e7 // max(1, len(R))))
        for i in range(0, len(V), step):
            P = V[i:i + step] @ RT; Q = np.abs(V[i:i + step]) @ RA; Q[Q == 0] = 1.0; best = min(best, (P / Q).min())
        return best
    for typ, which in (("closed", 0), ("open", 1), ("open", 2)):
        s1, s2 = M.START[typ]
        V1 = {(0, 0, -1): M.stack([A.mat(e, ns[0], Wv, 1, 9) for e in s1])} if which != 2 else {}
        V2 = {((1, 0, 0) if typ == "closed" else (0, 0, -1)): M.stack([A.mat(e, ns[0], Wv, 1, 9) for e in s2])} if which != 1 else {}
        for t in range(1, c + 1):
            n1, n2 = {}, {}
            for tag, V in V1.items():
                add(n1, tag, M.fw(M.MID11, ns[t], Wv, V)); r, b, j = tag; add(n2, (r + 1, b, t), M.fw(B.MID12, ns[t], Wv, V))
            for tag, V in V2.items():
                add(n2, tag, M.fw(B.MID22, ns[t], Wv, V)); r, b, j = tag; add(n1, (r, b + 1, j), M.fw(M.EMPTY, ns[t], Wv, V))
            V1 = {k: M.norm(np.vstack(v)) for k, v in n1.items()}; V2 = {k: M.norm(np.vstack(v)) for k, v in n2.items()}
        nm = "closed" if typ == "closed" else f"open{which}"
        for VD, RD in ((V1, R1), (V2, R2)):
            for tl, V in VD.items():
                for tr, R in RD.items():
                    if not len(V) or not len(R): continue
                    r = tl[0] + tr[0]; b = tl[1] + tr[1]; j = tl[2] if tl[0] else tr[2]
                    name = (nm,) + cap((r, b, j)); out[name] = min(out.get(name, np.inf), pair(V, R))
    return out

def label(name):
    typ, r, b, j = name
    if b: return f"{typ}: bounce (rises {'>=2' if r >= 2 else r})"
    if r == 0: return f"{typ}: {'no rise' if typ != 'open2' else 'starts at level 2, no bounce'}"
    if r == 1: return f"{typ}: one rise at j = {j}"
    return f"{typ}: >=2 rises, no bounce"

if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1].split(",")]; L = len(ns) - 1
    fs = [float(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0.3, 0.5, 0.7, 0.8, 0.85, 0.9, 0.95, 0.98, 0.99, 0.999, 1 - 1e-5, 1 + 1e-5]
    Ws = M.wclosed(ns); t0 = time.time(); res = {}
    for f in fs:
        for k, v in (enum_mitm if __import__('os').environ.get('MITM') else enum)(ns, Ws * f).items(): res.setdefault(k, {})[f] = v
    print(f"n = {ns} (T = {len(ns)}, L = {L}), W* = {Ws:.6f}  ({time.time()-t0:.0f}s)")
    for k in sorted(res, key=lambda k: (k[0], k[2], k[1], k[3])):
        neg = [f for f in fs if res[k][f] < -TOLR]; lo = max(neg) if neg else None
        hi = min([f for f in fs if lo is None or f > lo], default=None)
        thr = "nonneg on whole grid" if lo is None else (f"ratio in ({lo:g}, {hi:g}]" if hi is not None else f"NEG at f = {lo:g} (top of grid)")
        print(f"  {label(k):42s} {thr:30s} min@1+1e-5 = {res[k][fs[-1]]:+.2e}")
