# coverage audit v2: families R1ST/R2ST/SUBS/R1V must be complete within a group before the group covers a type
import os, re, itertools, collections
BASEK = ("PARAM", "JPAR", "FPAR", "TPAR", "S1MODE", "S2MODE", "J1")
FAMK = ("R1ST", "R2ST", "SUBS", "R1V0", "R1VMIN")
def parse(l): return dict(t.split("=", 1) for t in l.split())
def ok(f): return os.path.exists(f) and "failing on every domain: 0 []" in open(f).read()
DIRS = [("ps_I_even", "psr"), ("ps_pre_all", "psa"), ("ps_pre_r2", "psb"), ("ps_c1", "psc1"), ("ps_c2", "psc2"), ("ps_co", "psco"),
        ("ps_first", "psf"), ("ps_II_even", "ps2"), ("ps_II_split", "ps2s"), ("ps_II_first", "ps2f"), ("ps_II_odd", "ps3"),
        ("ps_II_odd_split", "ps3s"), ("ps_I_odd", "ps4"), ("ps_I_odd_split", "ps4s"), ("ps_r1", "psr1"), ("ps_r2", "psr2"),
        ("ps_so1", "pso"), ("ps_so2", "psp")]
runs = []
for lst, d in DIRS:
    if not os.path.exists(lst + ".txt"): print("no list", lst); continue
    for i, l in enumerate(open(lst + ".txt").read().split("\n"), 1):
        if l.strip(): runs.append((f"{lst}:{i}", parse(l), ok(f"{d}/{i}.log")))
for c in sorted(f for f in os.listdir("bnb") if f.endswith(".cfg")):     # a bnb tree that ends ALL PASS closes its root line
    lg = "bnb/" + c[:-4] + ".log"
    root = open("bnb/" + c).read().split("\n")[0]
    runs.append(("bnb/" + c, parse(root), os.path.exists(lg) and "RESULT ALL PASS" in open(lg).read()))
def chart_complete(vals):
    v = set(vals)
    if None in v: return True
    single = v & {"So", "Se"}; cone_o = "Co" in v or {"CoA", "CoS1", "CoS2"} <= v; cone_e = "Ce" in v or {"CeA", "CeS1", "CeS2"} <= v
    return ({"So"} <= v and cone_o) or ({"Se"} <= v and cone_e) or {"Ev", "Eo"} <= v or {"Ov", "Oo"} <= v
def subs_complete(qs):     # SUBS split trees: complete iff every leaf set closes (V==0 / V=+1 pairs), checked recursively
    S = [tuple(sorted(q.get("SUBS", "").split(","))) if q.get("SUBS") else () for q in qs]
    def comp(prefix):
        if prefix in S: return True
        nxt = {s[len(prefix)] for s in S if len(s) > len(prefix) and s[:len(prefix)] == prefix} if False else None
        kids = [s for s in S if set(prefix) < set(s)]
        vs = {re.split("==|=\+", t)[0] for s in kids for t in s if t not in prefix}
        for v in vs:
            a, b = tuple(sorted(prefix + (v + "==0",))), tuple(sorted(prefix + (v + "=+1",)))
            if comp(a) and comp(b): return True
        return False
    return comp(())
def group_ok(qs):
    by = collections.defaultdict(list)
    for q in qs: by[(q.get("R1V0"), q.get("R1VMIN"))].append(q)
    rv = set(by)
    if not ((None, None) in rv or {("1", None), (None, "1")} <= rv): return False
    for k, g in by.items():
        if k != (None, None) and (None, None) in rv: continue
        r1 = collections.defaultdict(list)
        for q in g: r1[q.get("R1ST")].append(q)
        good = [a for a, gg in r1.items() if (lambda r2: chart_complete(r2) and all(subs_complete(x) for x in r2.values()))(
            {b: [q for q in gg if q.get("R2ST") == b] for b in {q.get("R2ST") for q in gg}})]
        if not chart_complete(good): return False
    return True
key = lambda p: tuple(p.get(k, "") for k in BASEK)
bases = [r for r in runs if not any(k in r[1] for k in ("PREH", "BFIX", "BMIN", "R1ST", "SUBS"))]
def rng(p, fx, mn):
    if fx in p: return {int(p[fx])}
    if mn in p: return {v for v in (1, 2, 3) if v >= int(p[mn])}
    return {1, 2, 3}
rep = collections.Counter(); holes = []
for name, p, passed in bases:
    if passed: rep["base pass"] += 1; continue
    sp = [q for (_, q, o) in runs if o and key(q) == key(p) and any(k in q for k in ("PREH", "BFIX", "BMIN", "R1ST", "SUBS"))]
    grp = collections.defaultdict(list)
    for q in sp: grp[tuple((k, v) for k, v in sorted(q.items()) if k not in FAMK)].append(q)
    okg = [dict(g) for g, qs in grp.items() if group_ok(qs)]
    hp = ["odd", "even"] if p.get("J1") != "1" else ["none"]; miss = []
    for H, hh, c, b in itertools.product(hp, (1, 2, 3), (1, 2, 3), (1, 2, 3)):
        if hh == 1 and H != "none" and H == p.get("JPAR"): continue
        cov = any(((H == "none" and "PREH" not in q) or (H != "none" and (("PREH" in q and q.get("HPAR") == H and hh in rng(q, "HFIX", "HMIN")) or "PREH" not in q)))
                  and c in rng(q, "CFIX", "CMIN") and b in rng(q, "BFIX", "BMIN") for q in okg)
        if not cov: miss.append((H, hh, c, b))
    if miss: holes.append((name, " ".join(f"{k}={v}" for k, v in p.items()), miss))
    else: rep["base covered"] += 1
print(dict(rep), "bases", len(bases))
for h in holes: print("HOLE", *h)
