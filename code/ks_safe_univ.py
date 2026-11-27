"""UNIVERSAL-END version of ks_safe_seg.py: every segment uses the UNION of start rows (first-letter f-rows and middle
a-/c-rows) and of end columns (last-letter columns and middle b-/f-columns).  Then segment (u, v) is certified by the
universal certificate of the sub-path n_u..n_v at the same W, so the size-free problem is: the universal certificate
passes for every path at its own max K, and max K does not decrease when tiers are added.
RIGOROUS per-size certificate of the SAFE SIDE of Conjecture 51 for ALL W >= max_i K_i, including the SEGMENT words.
A generator word passes through the cut states a, b at cut letters (mid 0, 27-77): its value is a sum of products of
positive scalars (aa, bb, ab, fa, bc entries) and TIGHT SEGMENT values.  A tight segment runs from tier u to tier v > u:
 start row at u (first letter f-row if u = 0; an a-row of a middle letter, or the c-row of b -> c, if u > 0),
 tight letters 1-26 at tiers u+1..v-1, end column at v (a last letter's column if v = L; a b-column of a middle letter,
 or the f-column of f -> a, if v < L).  Each segment is certified as in ks_safe_exact.py:
 (1) dead words: Lemma 54 recursion; (2) alive words ending in a pure f/e column: entered-interval lemma;
 (3) alive words ending in a column with c_b > 0: crude monotone box bound.
Start/end data that depend on W are replaced by monotone majorants: each ratio r(n, W) used is certified monotone on
W >= 2n - 1 (symbolically, once), so sup / inf over W >= W0 is max / min of r(W0) and lim_{W->oo} r.  Intervals are
enlarged to meet the lemmas' hypotheses (h, l >= 1; D, E inside Y; dl, dh, el, eh >= 1) -- conservative.
Usage: ks_safe_seg.py T count seed [nmax]"""
import sys, random, math, pickle, sympy as sp
from fractions import Fraction as Fr
from ks_dead_exact import QS, qmax
from ks_alive_exact import CF, CM, CL, maxK, qmin
from ks_safe_exact import absq, setW
from ks_tletters import STATES, W, n
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}
s_, m_ = sp.symbols("s m", nonnegative=True)
RAW = {x: pickle.load(open(f"ks_tgens_{x}.pkl", "rb")) for x in ("first", "mid", "last")}
def table(Ld):
    return {nm[a] + nm[b]: sp.factor(sp.sympify(e)) for (a, b), e in Ld.items()}
def monotone(r):
    """'inc', 'dec', 'const' or None on W >= 2n-1, n >= 1."""
    d = sp.together(sp.diff(r, W)); a, b = sp.fraction(d)
    a = sp.expand(a.subs(W, 2 * n - 1 + s_).subs(n, 1 + m_)); b = sp.expand(b.subs(W, 2 * n - 1 + s_).subs(n, 1 + m_))
    if a == 0: return 'const'
    cb = sp.Poly(b, s_, m_).coeffs(); ca = sp.Poly(a, s_, m_).coeffs()
    bpos = all(c >= 0 for c in cb); bneg = all(c <= 0 for c in cb)
    if not (bpos or bneg): return None
    if all(c >= 0 for c in ca): return 'inc' if bpos else 'dec'
    if all(c <= 0 for c in ca): return 'dec' if bpos else 'inc'
    return None
def _uni_sign(p, nv, w0=None):
    """sign of polynomial p(W) on W >= w0 (default 2nv-1) if constant (by coefficients in s), else None."""
    q = sp.expand(p.subs(W, (2 * nv - 1 if w0 is None else w0) + s_))
    if q == 0: return 0
    if q.is_number: return 1 if q > 0 else -1
    c = sp.Poly(q, s_).coeffs()
    if all(x >= 0 for x in c): return 1
    if all(x <= 0 for x in c): return -1
    return None
class Ratio:
    """|num| / den or num / den (abs=True/False), num, den polynomials in (n, W); per n: sign/monotonicity on
    W >= 2n-1 certified by coefficients, sup / inf over W >= W0 = value at W0 or the limit."""
    def __init__(self, num, den, absval=False):
        self.num, self.den, self.absval = sp.sympify(num), sp.sympify(den), absval; self.cache = {}
    def _prep(self, nv, w0=None):
        key = (nv, w0)
        if key in self.cache: return self.cache[key]

        a, b = sp.fraction(sp.together(self.num.subs(n, nv) / self.den.subs(n, nv)))
        lowW = None if w0 in (None, -1) else w0
        sa, sb = _uni_sign(a, nv, lowW), _uni_sign(b, nv, lowW)
        if sb is not None and sb != 0 and sa is None and self.absval:
            # majorant: |a(W)| <= sum |a_k| W^k for W >= 0 (sign of a changes on the window)
            a = sum(abs(c) * W ** k for (k,), c in sp.Poly(sp.expand(a), W).terms()); sa = 1
        if sb is None or sb == 0 or (self.absval and sa is None): raise ValueError(f"sign not constant: {self.num}/{self.den} at n={nv}")
        e = a / b
        if self.absval and sa * sb < 0: e = -e
        if not e.has(W): mono = 'const'
        else:
            dd = sp.together(sp.diff(e, W)); x, y = sp.fraction(dd); sx, sy = _uni_sign(x, nv, lowW), _uni_sign(y, nv, lowW)
            if sx is None or sy is None: raise ValueError(f"not monotone: {e} at n={nv}")
            mono = 'const' if sx == 0 else ('inc' if sx * sy > 0 else 'dec')
        lim = sp.limit(e, W, sp.oo)
        a2, b2 = sp.fraction(sp.together(e))
        ca = [Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in sp.Poly(sp.expand(a2), W).all_coeffs()]
        cb = [Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in sp.Poly(sp.expand(b2), W).all_coeffs()]
        def f(Wq, ca=ca, cb=cb):      # exact Horner in Q(sqrt d); no float division
            num = QS(0); den = QS(0)
            for c in ca: num = num * Wq + c
            for c in cb: den = den * Wq + c
            return num / den
        self.cache[key] = (f, mono, lim); return self.cache[key]
    def P(self, nv, Wv):
        try: return self._prep(nv, -1)
        except ValueError:
            w0 = max(2 * nv - 1, math.floor(float(Wv.a) + float(Wv.b) * math.sqrt(QS.d)) - 1); return self._prep(nv, w0)
    def at(self, nv, Wv): f, _, _ = self.P(nv, Wv); return QS._c(f(Wv))
    def _lim(self, nv, Wv):
        _, _, lim = self.P(nv, Wv)
        if lim in (sp.oo, -sp.oo): return lim
        x = sp.Rational(lim); return QS(Fr(int(x.p), int(x.q)))
    def sup(self, nv, Wv):
        _, mono, _ = self.P(nv, Wv); v0 = self.at(nv, Wv)
        if mono in ('const', 'dec'): return v0
        L = self._lim(nv, Wv)
        return None if L == sp.oo else qmax(v0, L)
    def inf(self, nv, Wv):
        _, mono, _ = self.P(nv, Wv); v0 = self.at(nv, Wv)
        if mono in ('const', 'inc'): return v0
        L = self._lim(nv, Wv)
        return None if L == -sp.oo else qmin(v0, L)
    def sign(self, nv, Wv=None):
        a, b = sp.fraction(sp.together(self.num.subs(n, nv) / self.den.subs(n, nv)))
        sa, sb = _uni_sign(a, nv), _uni_sign(b, nv)
        if (sa is None or sb is None) and Wv is not None:
            w0 = max(2 * nv - 1, math.floor(float(Wv.a) + float(Wv.b) * math.sqrt(QS.d)) - 1); sa, sb = _uni_sign(a, nv, w0), _uni_sign(b, nv, w0)
        if sa is None or sb is None: raise ValueError("sign not constant")
        return sa * sb
def absr(e): return Ratio(sp.Abs(e)) if False else e
# ---- start rows and end columns (symbolic, with ratio objects) ----
def row_data(rw):
    """rw = dict with keys f, e, d, c (symbolic)."""
    ff, fe, fd, fc = (rw.get(k, sp.Integer(0)) for k in "fedc")
    D = {"has_fe": ff != 0, "has_K": fd != 0 or fc != 0}
    assert not (D["has_K"] and fc == 0), ("K row without fc", rw)
    if ff != 0: D["y"] = Ratio(fe, ff)
    if fc != 0:
        D["box"] = {k: Ratio(v, fc, True) for k, v in (("fd", fd), ("ff", ff), ("fe", fe))}
        D["fc"] = Ratio(fc, 1)
    return D
def col_data(cl):
    fb, eb, db, cb = (cl.get(k, sp.Integer(0)) for k in "fedc")
    D = {"pure_fe": cb == 0 and db == 0 and (fb != 0 or eb != 0), "cb": cb}
    if fb != 0 or eb != 0:
        D["fb"] = Ratio(fb, 1); D["eb"] = Ratio(eb, 1)
        if eb != 0 and fb != 0: D["fb_over_eb"] = Ratio(fb, eb, True)
    if cb != 0:
        D["box"] = {k: Ratio(v, cb, True) for k, v in (("db", db), ("eb", eb), ("fb", fb))}; D["cbr"] = Ratio(cb, 1)
    if db != 0 and cb == 0: raise ValueError("column with db but no cb")
    return D
def uniq(lst):
    seen = {}; [seen.setdefault(str(sorted(x.items())), x) for x in lst]; return list(seen.values())
FIRST_ROWS = uniq([{k[1]: v for k, v in table(L).items() if k[0] == 'f' and k[1] in "fedc"} for L in RAW["first"]])
MID_ROWS = uniq([{k[1]: v for k, v in table(L).items() if k[0] in 'ab' and k[1] in "fedc"} for L in RAW["mid"]])
LAST_COLS = uniq([{k[0]: v for k, v in table(L).items() if k[1] == 'b' and k[0] in "fedc"} for L in RAW["last"]])
MID_COLS = uniq([{k[0]: v for k, v in table(L).items() if k[1] in 'ba' and k[0] in "fedc"} for L in RAW["mid"]])
FIRST_ROWS = [r for r in FIRST_ROWS if r]; MID_ROWS = [r for r in MID_ROWS if r]; LAST_COLS = [c for c in LAST_COLS if c]; MID_COLS = [c for c in MID_COLS if c]
SYM_ROWS = {'first': FIRST_ROWS, 'mid': MID_ROWS}; SYM_COLS = {'last': LAST_COLS, 'mid': MID_COLS}
MID_SYM = [table(L_) for L_ in RAW['mid']]
FR, MR, LC, MC = ([row_data(r) for r in FIRST_ROWS], [row_data(r) for r in MID_ROWS], [col_data(c) for c in LAST_COLS], [col_data(c) for c in MID_COLS])
# scalar entries (aa, bb, ab, fa, bc) nonnegative
for typ in RAW:
    for L_ in RAW[typ]:
        for k, v in table(L_).items():
            if k in ("aa", "bb", "ab", "fa", "bc"):
                x = sp.expand(sp.numer(sp.together(v)).subs(W, 2 * n - 1 + s_).subs(n, 1 + m_))
                assert x == 0 or all(c >= 0 for c in sp.Poly(x, s_, m_).coeffs()) or x.is_number and x >= 0, (typ, k, v)

t_ = sp.Symbol("t", nonnegative=True)
def qs_sym(x): return sp.Rational(x.a.numerator, x.a.denominator) + sp.Rational(x.b.numerator, x.b.denominator) * sp.sqrt(QS.d)
def poly_nonneg_above(expr, W0s):
    """expr(W) >= 0 for all W >= W0: substitute W = W0 + t, all coefficients in t nonnegative (exact algebraic)."""
    p = sp.expand(expr.subs(W, W0s + t_))
    if p == 0: return True
    for c in sp.Poly(p, t_).all_coeffs():
        c = sp.nsimplify(sp.radsimp(c)) if c.has(sp.sqrt) else c
        if not (c >= 0 if c.is_number else False): 
            if sp.N(c, 60) < -1e-50: return False
            if not sp.simplify(c).is_nonnegative: return False
    return True
def direct_pairs(rows_sym, cols_sym, W0s):
    for r in rows_sym:
        for c in cols_sym:
            if not poly_nonneg_above(sum(r[k] * c[k] for k in "fedc"), W0s): return False
    return True

from functools import lru_cache
@lru_cache(maxsize=None)
def wcoeffs(expr_str, nv):
    """integer coefficients (low -> high) of an entry, a polynomial in W, at n = nv"""
    e = sp.sympify(expr_str).subs(n, nv); e = sp.expand(e)
    if e == 0: return (Fr(0),)
    p = sp.Poly(e, W); cs = p.all_coeffs()[::-1]
    return tuple(Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in cs)
def padd(a, b):
    m = max(len(a), len(b)); return [(a[i] if i < len(a) else QS(0)) + (b[i] if i < len(b) else QS(0)) for i in range(m)]
def pmul(a, b):
    r = [QS(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] = r[i + j] + x * y
    return r
def pscale(a, c): return [x * c for x in a]
def pshift(a, w0):
    """coefficients of a(w0 + t) in t"""
    r = [QS(0)] * len(a)
    for k, ck in enumerate(a):
        for j in range(k + 1):
            r[j] = r[j] + ck * math.comb(k, j) * (w0 ** (k - j))
    return r
def P_(expr, nv): return [QS(c) for c in wcoeffs(str(expr), nv)]
def direct_pairs(rows_poly, cols_poly, W0):
    for r in rows_poly:
        for c in cols_poly:
            tot = [QS(0)]
            for k in "fedc": tot = padd(tot, pmul(r[k], c[k]))
            if any(x.sign() < 0 for x in pshift(tot, W0)): return False
    return True
DEBUG = False
def seg_ok(ns, u, v, Wv):
    """Certify the tight segment from tier u to tier v (v > u) at W = Wv (valid for all W >= Wv)."""
    Z = QS(0); rows = FR + MR; cols = LC + MC; nu, nv = ns[u], ns[v]
    g = lambda d, k, t: QS._c(d[k](ns[t], Wv)) if k in d else Z
    rho = lambda m: (Wv + 1) / (Wv - m + 1)
    ys_all, ys_dead, ys_ent = [], [], []
    for D in rows:
        if not D["has_fe"]: continue
        hi_, lo_ = D["y"].sup(nu, Wv), D["y"].inf(nu, Wv)
        if hi_ is None or lo_ is None: return False, "row y unbounded"
        ys_all += [hi_, lo_]; (ys_ent if D["has_K"] else ys_dead).extend([hi_, lo_])
    one = QS(1)
    h = qmax(one, *ys_all) if ys_all else one; l = qmax(one, *[-y for y in ys_all]) if ys_all else one
    dh = qmax(one, *ys_dead) if ys_dead else one; dl = qmax(one, *[-y for y in ys_dead]) if ys_dead else one
    eh = qmax(one, *ys_ent) if ys_ent else one; el = qmax(one, *[-y for y in ys_ent]) if ys_ent else one
    h = qmax(h, dh, eh); l = qmax(l, dl, el); Y = {u: (l, h)}
    for t in range(u + 1, v):
        m = ns[t]; r = rho(m)
        h2 = qmax((m + 1) * l, QS(m + 1) + m * h, r * (1 + m * h)); l2 = qmax(m + (m + 1) * h, m * r * l, r * (m + h))
        dh2 = qmax((m + 1) * dl, m * r * h, m * l, m + m * h); dl2 = qmax(m + (m + 1) * dh, m * r * l, m + m * h, r * (m + dh))
        eh2 = qmax((m + 1) * el, r * (1 + m * h), 1 + m * l, m + 1 + m * h); el2 = qmax(m + (m + 1) * eh, r * (m * l - 1), m - 1 + m * h, r * (m + eh))
        h, l, dh, dl, eh, el = h2, l2, dh2, dl2, eh2, el2
        h = qmax(h, dh, eh); l = qmax(l, dl, el); Y[t] = (l, h)   # keep D, E inside Y (conservative)
    # (1) dead and (2) pure f/e: f/e columns
    for C in cols:
        if "fb" not in C: continue
        for which, ends in (("dead", (dl, dh)), ("ent", (el, eh))):
            if which == "ent" and not C["pure_fe"]: continue
            for mag, sy in ((ends[0], -1), (ends[1], 1)):
                fbs = C["fb"].sign(nv, Wv) if C["fb"].num != 0 else 0; ebs = C["eb"].sign(nv, Wv) if C["eb"].num != 0 else 0
                if ebs * sy >= 0:
                    if fbs < 0: return False, "fb < 0"
                    continue
                if fbs <= 0: return False, f"{which} column fb <= 0 against adverse y"
                inf_ = C["fb_over_eb"].inf(nv, Wv)
                if inf_ is None or (inf_ - mag).sign() < 0:
                    if DEBUG: print("DEBUG", which, C["fb"].num, C["eb"].num, "inf", inf_.a, inf_.b, "mag", mag.a, mag.b, "d", QS.d)
                    return False, f"{which} f/e column"
    # (3) box over columns with cb > 0
    S = Pm = Q = Z; anyc = False
    for C in cols:
        if "box" not in C: continue
        if C["cbr"].sign(nv, Wv) <= 0: return False, "column cb <= 0"
        anyc = True; b = C["box"]
        sd, se, sf = b["db"].sup(nv, Wv), b["eb"].sup(nv, Wv), b["fb"].sup(nv, Wv)
        if None in (sd, se, sf): return False, "column ratio unbounded"
        S, Pm, Q = qmax(S, sd), qmax(Pm, sf), qmax(Q, se)
    if not anyc: return True, None
    colsym = [{k: P_(c.get(k, 0), nv) for k in "fedc"} for c in (LAST_COLS + MID_COLS) if c.get('c', 0) != 0]
    for i in range(v - 1, u - 1, -1):
        if i == v - 1:      # no carrier tail: exact pairing, polynomial in W >= W0
            if i == u:
                rs = [{k: P_(r.get(k, 0), nu) for k in "fedc"} for r in (FIRST_ROWS + MID_ROWS) if r.get('c', 0) != 0 or r.get('d', 0) != 0]
            else:
                lmag, hmag = Y[i - 1]; rs = []
                for k in range(17, 27):
                    d = MID_SYM[k]; P = lambda key: P_(d.get(key, 0), ns[i])
                    for y in (-lmag, hmag):
                        rs.append({'f': P('ff'), 'e': padd(P('fe'), pscale(P('ee'), y)), 'd': P('fd'), 'c': padd(P('fc'), pscale(P('ec'), y))})
            if not direct_pairs(rs, colsym, Wv): return False, ("pair", i)
            if i == u: break
            nS = nP = nQ = Z
            for d in CM[7:17]:
                cc = g(d, 'cc', i); dd, dc, ee, ff, fe = (absq(g(d, k, i)) for k in ("dd", "dc", "ee", "ff", "fe"))
                nS = qmax(nS, (dd * S + dc) / cc); nP = qmax(nP, (ff * Pm + fe * Q) / cc); nQ = qmax(nQ, ee * Q / cc)
            S, Pm, Q = nS, nP, nQ
            continue
        if i == u:
            for D in rows:
                if "box" not in D: continue
                if D["fc"].sign(nu, Wv) <= 0: return False, "row fc <= 0"
                b = D["box"]; vals = [b[k].sup(nu, Wv) for k in ("fd", "ff", "fe")]
                if None in vals: return False, "row ratio unbounded"
                if (1 - vals[0] * S - vals[1] * Pm - vals[2] * Q).sign() < 0: return False, ("box-row", i)
        else:
            lmag, hmag = Y[i - 1]
            for d in CM[17:27]:
                fc = g(d, 'fc', i); ff, fe, ee, fd, ec = (g(d, k, i) for k in ("ff", "fe", "ee", "fd", "ec"))
                for Ym, sy in ((lmag, -1), (hmag, 1)):
                    adverse = absq(ec) / fc * Ym if ec.sign() * sy < 0 else Z
                    val = 1 - adverse - absq(fd) / fc * S - absq(ff) / fc * Pm - (absq(fe) / fc + absq(ee) / fc * Ym) * Q
                    if val.sign() < 0: return False, ("box", i)
            nS = nP = nQ = Z
            for d in CM[7:17]:
                cc = g(d, 'cc', i); dd, dc, ee, ff, fe = (absq(g(d, k, i)) for k in ("dd", "dc", "ee", "ff", "fe"))
                nS = qmax(nS, (dd * S + dc) / cc); nP = qmax(nP, (ff * Pm + fe * Q) / cc); nQ = qmax(nQ, ee * Q / cc)
            S, Pm, Q = nS, nP, nQ
    return True, None
def certify_all(ns):
    (a, D), imax = maxK(ns); Wv = setW(a, D); L = len(ns) - 1; bad = []
    for u in range(L):
        for v in range(u + 1, L + 1):
            ok, why = seg_ok(ns, u, v, Wv)
            if not ok: bad.append((u, v, why))
    return bad, imax
if __name__ == "__main__":
    T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); NM = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    random.seed(SEED); nfail = 0
    for _ in range(CNT):
        ns = [random.randint(1, NM) if random.random() < .8 else random.randint(1, 40) for _ in range(T)]
        bad, i = certify_all(ns)
        if bad: nfail += 1; print("FAIL", ns, i, bad[:4], flush=True)
    print(f"T = {T}: {CNT} sizes, all segments certified for W >= max K: failures {nfail}", flush=True)
