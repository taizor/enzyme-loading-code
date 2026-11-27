"""EXACT dead-side certificate for Conjecture 51 at given sizes, via the interval recursion (Y-lemma ks_ylemma.py, dead
lemma ks_dlemma.py, last-letter lemma ks_lastlemma.py):
  h' = max((n+1) l, n+1+n h, rho(1+n h)),  l' = max(n+(n+1) h, n rho l, rho(n+h)),
  dh' = max((n+1) dl, n rho h, n l, n+n h), dl' = max(n+(n+1) dh, n rho l, n+n h, rho(n+dh)),
  start h = n0+1, l = n0 rho0, dh = n0, dl = n0 rho0;  safe iff (n_L+1) dl <= W+1 and n_L dh <= W-n_L+1 at tier L-1.
All ends are nonincreasing in W and the bounds increase, so checking W = max_i K_i suffices for all larger W.
Arithmetic exact in Q(sqrt d) (class QS).  Usage: ks_dead_exact.py T count seed [nmax]"""
import sys, random, math
from fractions import Fraction as Fr
class QS:
    d = 0
    def __init__(s, a, b=0): s.a, s.b = Fr(a), Fr(b)
    def _c(o): return o if isinstance(o, QS) else QS(o)
    def __add__(s, o): o = QS._c(o); return QS(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = QS._c(o); return QS(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return QS._c(o) - s
    def __mul__(s, o): o = QS._c(o); return QS(s.a * o.a + s.b * o.b * QS.d, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = QS._c(o); nrm = o.a * o.a - o.b * o.b * QS.d
        return QS((s.a * o.a - s.b * o.b * QS.d) / nrm, (s.b * o.a - s.a * o.b) / nrm)
    def __neg__(s): return QS(-s.a, -s.b)
    def __pow__(s, k):
        r = QS(1)
        for _ in range(k): r = r * s
        return r
    def __rtruediv__(s, o): return QS._c(o) / s
    def sign(s):
        sa = (s.a > 0) - (s.a < 0); sb = (s.b > 0) - (s.b < 0)
        if sb == 0 or QS.d == 0: return sa
        if sa == 0: return sb
        if sa == sb: return sa
        c = s.a * s.a - s.b * s.b * QS.d
        return sa if c > 0 else (0 if c == 0 else sb)
    def __ge__(s, o): return (s - o).sign() >= 0
    def __gt__(s, o): return (s - o).sign() > 0
def qmax(*xs):
    m = xs[0]
    for x in xs[1:]:
        if x > m: m = x
    return m
def forms_exact(ns):
    """max_i K_i as QS (linear forms rational; even-T even-i largest root of W^2 - b W - c)."""
    T = len(ns); L = T - 1; P = lambda k: math.prod(ns[q] + 1 for q in range(k, T)); B = {-1: 0}
    for t in range(T): B[t] = (ns[t] + 1) * B[t - 1] + (2 if t % 2 else 1) * ns[t] if t > 0 else ns[0]
    cands = []
    for i in range(T):
        A = sum(ns[j] * P(j + 1) for j in range(i + 1, T) if (j - (L - 1)) % 2 == 0)
        if T % 2 == 1: cands.append((Fr(ns[i] * (B[i - 1] + 1 + i % 2) * P(i + 1) + A - 1), 0))
        elif i % 2 == 1: cands.append((Fr(ns[i] * (B[i - 1] + 2) * P(i + 1) + A - 1), 0))
        else:
            Kp = ns[i] * ((B[i - 1] + 1) * P(i + 1) + 1) + A - 1; b = Kp - 1; c = Kp - ns[i] * A
            cands.append((Fr(b, 2), b * b + 4 * c))      # (b + sqrt(D))/2
    return cands
def dead_safe_exact(ns):
    import mpmath as mp
    mp.mp.dps = 120          # argmax chosen at 120 digits: forms can tie to 1e-17 relative (float picked the wrong one)
    cands = forms_exact(ns); fl = [mp.mpf(a.numerator) / a.denominator + (mp.sqrt(D) / 2 if D else 0) for a, D in cands]
    i = max(range(len(fl)), key=fl.__getitem__)
    a, D = cands[i]
    if D:
        r = math.isqrt(D)
        if r * r == D: QS.d = 0; Wv = QS(a + Fr(r, 2))
        else: QS.d = D; Wv = QS(a, Fr(1, 2))
    else: QS.d = 0; Wv = QS(a)
    T = len(ns); L = T - 1; rho = lambda n: (Wv + 1) / (Wv - n + 1)
    n0 = ns[0]; h, l, dh, dl = QS(n0 + 1), n0 * rho(n0), QS(n0), n0 * rho(n0)
    for t in range(1, L):
        n = ns[t]; r = rho(n)
        h2 = qmax((n + 1) * l, QS(n + 1) + n * h, r * (1 + n * h)); l2 = qmax(n + (n + 1) * h, n * r * l, r * (n + h))
        dh2 = qmax((n + 1) * dl, n * r * h, n * l, n + n * h); dl2 = qmax(n + (n + 1) * dh, n * r * l, n + n * h, r * (n + dh))
        h, l, dh, dl = h2, l2, dh2, dl2
    nL = ns[L]; s1 = (Wv + 1 - (nL + 1) * dl).sign(); s2 = (Wv - nL + 1 - nL * dh).sign()
    return s1 >= 0 and s2 >= 0, (s1, s2), i
if __name__ == "__main__":
    T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); NM = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    random.seed(SEED); bad = 0; tight = 0
    for _ in range(CNT):
        ns = [random.randint(1, NM) if random.random() < .8 else random.randint(1, 40) for _ in range(T)]
        ok, sg, i = dead_safe_exact(ns); bad += not ok; tight += 0 in sg
        if not ok: print("FAIL", ns, sg, i, flush=True)
    print(f"T = {T}: {CNT} sizes, dead side exact at W = max K: failures {bad}, tight (equality) {tight}", flush=True)
