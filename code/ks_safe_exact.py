"""RIGOROUS per-size certificate of the SAFE SIDE of Conjecture 51 for ALL W >= max_i K_i (exact, Q(sqrt d)).
Every generator word is (Lemma: single entry) one of
 (1) DEAD: Lemma 54 recursion (ks_ylemma, ks_dlemma, ks_lastlemma); ends nonincreasing in W.
 (2) ALIVE with a pure f/e ray at the end (last letter 3 or 4, c_b = 0): entered-interval lemma (ks_elemma):
       E_0 = [-(n0-1) rho0, n0+1] (first letters 3-6);  ehi' = max((n+1) el, rho(1+n h), 1+n l, n+1+n h),
       el' = max(n+(n+1) ehi, rho(n l - 1), n-1+n h, rho(n+ehi));  safe iff n_L ehi <= W-n_L+1 and n_L el <= W+1.
       Ends nonincreasing in W.
 (3) ALIVE with c_b > 0: crude MONOTONE bound.  |s| <= S, |p| <= Pm, |q| <= Q over carrier tails, with every ratio
       (|dd|/cc, |dc|/cc, |ee|/cc, ff/cc, |fe|/cc, |db|/cb, |eb|/cb, fb/cb) nonincreasing in W (ks_ratio_mono.py; the four
       exceptions replaced by majorants: fb/cb <= 1 for last 7, 9; |eb|/cb (last 11), |db|/cb (last 12) <= n/(W+1)).
       Entry (fc > 0): 1 - [ec*y < 0] |ec/fc||y| - |fd/fc| S - (ff/fc) Pm - (|fe/fc| + |ee/fc||y|) Q >= 0, every term
       nonincreasing in W, so W = max K suffices.
Usage: ks_safe_exact.py T count seed [nmax]"""
import sys, random, math
from fractions import Fraction as Fr
from ks_dead_exact import QS, qmax, forms_exact
from ks_alive_exact import CF, CM, CL, maxK, qmin
def absq(x):
    x = QS._c(x); return -x if x.sign() < 0 else x
def setW(a, D):
    if D:
        r = math.isqrt(D)
        if r * r == D: QS.d = 0; return QS(a + Fr(r, 2))
        QS.d = D; return QS(a, Fr(1, 2))
    QS.d = 0; return QS(a)
def certify(ns):
    (a, D), imax = maxK(ns); Wv = setW(a, D); T = len(ns); L = T - 1; Z = QS(0)
    g = lambda d, k, t: QS._c(d[k](ns[t], Wv)) if k in d else Z
    rho = lambda m: (Wv + 1) / (Wv - m + 1); n0 = ns[0]
    h, l, dh, dl = QS(n0 + 1), n0 * rho(n0), QS(n0), n0 * rho(n0); eh, el = QS(n0 + 1), (n0 - 1) * rho(n0)
    Y = [(l, h)]
    for t in range(1, L):
        m = ns[t]; r = rho(m)
        h2 = qmax((m + 1) * l, QS(m + 1) + m * h, r * (1 + m * h)); l2 = qmax(m + (m + 1) * h, m * r * l, r * (m + h))
        dh2 = qmax((m + 1) * dl, m * r * h, m * l, m + m * h); dl2 = qmax(m + (m + 1) * dh, m * r * l, m + m * h, r * (m + dh))
        eh2 = qmax((m + 1) * el, r * (1 + m * h), 1 + m * l, m + 1 + m * h); el2 = qmax(m + (m + 1) * eh, r * (m * l - 1), m - 1 + m * h, r * (m + eh))
        h, l, dh, dl, eh, el = h2, l2, dh2, dl2, eh2, el2; Y.append((l, h))
    nL = ns[L]
    dead = (Wv + 1 - (nL + 1) * dl).sign() >= 0 and (Wv - nL + 1 - nL * dh).sign() >= 0
    fe_ray = (Wv - nL + 1 - nL * eh).sign() >= 0 and (Wv + 1 - nL * el).sign() >= 0
    # (3) crude box
    S = Pm = Q = Z
    for k, d in enumerate(CL):
        cb = g(d, 'cb', L)
        if cb.sign() <= 0: continue
        fb = QS(1) if k in (7, 9) else g(d, 'fb', L) / cb
        eb = nL / (Wv + 1) if k == 11 else absq(g(d, 'eb', L)) / cb
        db = nL / (Wv + 1) if k == 12 else absq(g(d, 'db', L)) / cb
        S, Pm, Q = qmax(S, db), qmax(Pm, absq(fb)), qmax(Q, eb)
    box = True
    for i in range(L - 1, -1, -1):
        if i == 0: lefts = [(d, 0, None) for d in CF[3:8]]
        else: lefts = [(d, i, y) for d in CM[17:27] for y in ("lo", "hi")]
        for d, t, y in lefts:
            fc = g(d, 'fc', t); ff, fe, ee, fd, ec = (g(d, k, t) for k in ("ff", "fe", "ee", "fd", "ec"))
            if y is None: Ym, adverse = Z, Z
            else:
                lmag, hmag = Y[i - 1]; Ym = lmag if y == "lo" else hmag; sy = -1 if y == "lo" else 1
                adverse = absq(ec) / fc * Ym if ec.sign() * sy < 0 else Z
            v = 1 - adverse - absq(fd) / fc * S - absq(ff) / fc * Pm - (absq(fe) / fc + absq(ee) / fc * Ym) * Q
            if v.sign() < 0: box = False; break
        if not box: break
        if i >= 1:
            nS = nP = nQ = Z
            for d in CM[7:17]:
                cc = g(d, 'cc', i); dd, dc, ee, ff, fe = (absq(g(d, k, i)) for k in ("dd", "dc", "ee", "ff", "fe"))
                nS = qmax(nS, (dd * S + dc) / cc); nP = qmax(nP, (ff * Pm + fe * Q) / cc); nQ = qmax(nQ, ee * Q / cc)
            S, Pm, Q = nS, nP, nQ
    return dead, fe_ray, box, imax
if __name__ == "__main__":
    T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); NM = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    random.seed(SEED); fails = {"dead": 0, "fe_ray": 0, "box": 0}
    for _ in range(CNT):
        ns = [random.randint(1, NM) if random.random() < .8 else random.randint(1, 40) for _ in range(T)]
        dead, fer, box, i = certify(ns)
        for k, v in (("dead", dead), ("fe_ray", fer), ("box", box)):
            if not v: fails[k] += 1
        if not (dead and fer and box): print("FAIL", ns, dead, fer, box, i, flush=True)
    print(f"T = {T}: {CNT} sizes, safe side certified for all W >= max K; failures {fails}", flush=True)
