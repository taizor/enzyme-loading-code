import os as _os, sys as _sys; _sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..'))
from prefix_loader import prefix_src
# semantic word-level coverage audit of the kind-(d1) prefix/c/b splits: for every base config that fails directly, every concrete
# prefix (tiers 1..j-1, sizes 1..4), every c = n_L and b = n_s in 1..4 must be matched by some PASSING line (exact chart membership)
import os, re, itertools, collections
from fractions import Fraction as F
exec(prefix_src("audit_cover2.py", "def chart_complete"))          # loads runs, parse, ok, BASEK
def seg_eg(ns, a, b):   # tiers a..b (1-based positions), exact (e, g)
    Q, e = 1, 0
    for t in range(a, b + 1):
        n = ns[t - 1]; e = e * (n + 1) + (n if t % 2 else 0); Q *= n + 1
    return e, Q - 1 - e
def solve2(a11, a12, a21, a22, r1, r2):
    d = a11 * a22 - a12 * a21
    return (F(r1 * a22 - a12 * r2, d), F(a11 * r2 - a21 * r1, d))
def chart_params(md, e, g, hh, vmin, v0, k):     # returns dict of param values (E, G, U) or None; k = number of tiers in segment
    if md is None: return {"E": e, "G": g}
    if md in ("So", "Se"):
        if k != 1: return None
        if md == "So": return {"E": e - 1, "G": 0} if g == 0 and e >= 1 else None
        return {"E": 0, "G": g - 1} if e == 0 and g >= 1 else None
    if md in ("Co", "Ce"):
        if k == 1: return None
        x, y = (e, g) if md == "Co" else (g, e)
        s, t = solve2(2 * hh + 1, 1, 1, 2 * hh, x, y)
        return {"E": s, "G": t} if s >= 0 and t >= 0 else None
    if md[:2] in ("Co", "Ce") and md[2:] in ("A", "S1", "S2"):
        if k < 2: return None
        x, y = (e, g) if md.startswith("Co") else (g, e)
        if md.endswith("A"):
            s, t = solve2(2 * hh + 1, 1, 1, 2 * hh, x - 1, y - 2); return {"E": s, "G": t} if s >= 0 and t >= 0 else None
        if md.endswith("S1"):
            t = F(x - 1)
            if t < 0: return None
            u = (y - 2 - 2 * hh * t) / F(2 * hh - 2) if hh > 1 else None
            return {"E": 0, "G": t, "U": u} if u is not None and 0 <= u <= 1 else None
        s = F(y - 2)
        if s < 0: return None
        u = (x - 1 - (2 * hh + 1) * s) / F(4 * hh + 1)
        return {"E": s, "G": 0, "U": u} if 0 <= u <= 1 else None
    fam = {"Ev": lambda v: (2 * v, v), "Eo": lambda v: (v, 2 * v + 1), "Ov": lambda v: (v, 2 * v), "Oo": lambda v: (2 * v + 1, v)}[md]
    for v in range(0, e + g + 2):
        if fam(v) == (e, g) and (v == 0 if v0 else v >= vmin): return {"E": v - (0 if v0 else vmin), "G": 0}
    return None
def subs_ok(subs, vals):
    for t in (subs.split(",") if subs else []):
        m = re.match(r"(\w+)(==|=\+)(\d+)", t); v, op, k = m.group(1), m.group(2), int(m.group(3))
        if v not in vals: return None          # a SUBS on a non-prefix variable: handled only via bnb trees
        if op == "==" and vals[v] != k: return False
        if op == "=+" and not vals[v] >= k: return False
    return True
def rngv(q, fx, mn, x):
    if fx in q: return x == int(q[fx]), 0
    if mn in q: return x >= int(q[mn]), x - int(q[mn])
    return True, None
def applies(q, ns, c, b):
    okc, C = rngv(q, "CFIX", "CMIN", c); okb, B = rngv(q, "BFIX", "BMIN", b)
    if not (okc and okb): return False
    j = len(ns) + 1
    if "PREH" not in q:
        vals = {"C": C}; r = subs_ok(q.get("SUBS"), vals); return r is not False and r is not None or not q.get("SUBS")
    for h in range(1, j):
        if (h % 2 == 1) != (q.get("HPAR") == "odd"): continue
        hh = ns[h - 1]; okh, H = rngv(q, "HFIX", "HMIN", hh)
        if not okh: continue
        if q.get("R2EMPTY") and h != j - 1: continue
        r1 = ns[:h - 1]; r2 = ns[h:]
        if q.get("R1ST") in ("Co", "Ce", "So", "Se", "CoA", "CoS1", "CoS2", "CeA", "CeS1", "CeS2") and any(x > hh for x in r1): continue
        if q.get("R1ST") in ("Ev", "Eo", "Ov", "Oo") and any(x != 1 for x in r1): continue
        if q.get("R2ST") and any(x > hh for x in r2): continue
        e1, g1 = seg_eg(ns, 1, h - 1) if h > 1 else (0, 0); e2, g2 = seg_eg(ns, h + 1, j - 1) if h < j - 1 else (0, 0)
        md1 = q.get("R1ST")
        if md1 and md1[0] in "OC" and md1[:2] != "Ce" and h > 1 and (h - 1) % 2 == 0: continue   # chart ending odd needs h-1 odd
        if md1 and (md1[0] == "E" or md1[:2] == "Ce" or md1 == "Se") and h > 1 and (h - 1) % 2 == 1: continue
        p1 = chart_params(md1, e1, g1, hh, int(q.get("R1VMIN", 0)), q.get("R1V0"), h - 1)
        if p1 is None and not (h == 1 and md1 in (None, "Co", "Ce")): continue
        if p1 is None: p1 = {"E": 0, "G": 0}
        md2 = q.get("R2ST")
        if md2 and h < j - 1 and ((j - 1) % 2 == 1) != (md2[1] == "o"): continue
        p2 = chart_params(md2, e2, g2, hh, 0, None, j - 1 - h) if h < j - 1 else ({"E": 0, "G": 0} if md2 in (None, "Co", "Ce") else None)
        if p2 is None: continue
        vals = {"C": C, "H": H, "R1E": p1["E"], "R1G": p1["G"], "R2E": p2["E"], "R2G": p2["G"]}
        r = subs_ok(q.get("SUBS"), vals)
        if r: return True
    return False
SPLK = {"PREH","HPAR","HFIX","HMIN","CFIX","CMIN","BFIX","BMIN","R1ST","R2ST","R1V0","R1VMIN","R2EMPTY","SUBS"}
bk = lambda p: tuple(sorted((k, v) for k, v in p.items() if k not in SPLK))
BB = collections.defaultdict(list)
for n_, p, o in runs: BB[bk(p)].append((n_, p, o))
tot = collections.Counter(); bad = []
for kb, L in BB.items():
    p = dict(kb); sp = [q for (_, q, o) in L if o]
    if not p.get("NOX"):     # NOX drops the nonnegative W1^2 Q2 term: a passing NOX twin is a weaker bound valid for every letter
        tw = tuple(sorted(kb + (("NOX", "1"),)))
        sp += [q for (_, q, o) in BB.get(tw, []) if o]
    jr = [1] if p.get("J1") == "1" else [j for j in range(2, 8) if (j % 2 == 1) == (p["JPAR"] == "odd")]
    brange = (1,) if p.get("NOX") else (1, 2, 3, 4)
    miss = 0; ex = None; n = 0
    for j in jr:
        for ns in itertools.product((1, 2, 3, 4), repeat=j - 1):
            if len(ns) > 4 and max(ns) > 2: continue
            for c, b in itertools.product((1, 2, 3, 4), brange):
                n += 1
                if not any(applies(q, list(ns), c, b) for q in sp): miss += 1; ex = ex or (ns, c, b)
    tot["checked words"] += n
    if miss: bad.append((" ".join(f"{k}={v}" for k, v in p.items()), miss, n, ex))
    else: tot["base covered"] += 1
print(dict(tot), "bases", len(BB))
for x in bad: print("UNCOVERED", *x)
