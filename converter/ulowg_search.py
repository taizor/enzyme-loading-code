#!/usr/bin/env python3
"""Phase 11 (continued): multiplier certificates on parameterized regions (EnzymeLoadingLean/ULowG.lean).
A spec (bConst, bOff, cConst, cOff, xOff, fOff): b = bOff or bOff + B, c = cOff or cOff + C, X - Pi = xOff + E,
2Z - Pi = fOff + F; constraints extras2 (bL, W_link_odd, b0, bL2).  Inputs from the Lean data only; exact check.
Usage: python3 -I converter/ulowg_search.py <repo> <out.json> split|base4 u ..."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
kind = sys.argv[3]; us = [int(x) for x in sys.argv[4:]]; repo, out = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], '--ext']
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ulowm_search.py')).read().split("if __name__")[0]
exec(src)
SPLIT = [(bc, bo, cc_, co, 1, 0) for (bc, bo) in ((True, 1), (True, 2), (False, 3)) for (cc_, co) in ((True, 1), (True, 2), (False, 3))]
BASE4 = [(False, 1, False, 1, 21, 20)]
def sub_spec(e, s):
    bc, bo, cc_, co, xo, fo = s
    m = {B: (bo - 1) if bc else (bo - 1) + B, C: (co - 1) if cc_ else (co - 1) + C, E: (xo - 1) + E, F: fo + F}
    return sp.expand(sp.sympify(e).subs(m, simultaneous=True))
def cases_spec(R_, u, s):
    sf, s1, s2 = (S(leandata.kpoly_sympy(p, b, c, W)) for p in R_.upart(u))
    res = []
    for key in CASES:
        par, g1, g2, big = key
        bd, cons = pieceBnd(-s1, -s2, par, g1, g2, big)
        res.append((key, D_(sub_spec(sf - bd, s)), [D_(sub_spec(x, s)) for x in cons + extras(par)]))
    return res
R_ = leandata.Repo(repo)
specs = SPLIT if kind == 'split' else BASE4
res = json.load(open(out)) if os.path.exists(out) else {}
for u in us:
    t0 = time.time(); doms = []
    for s in specs:
        doms.append([certify(p, gs) for key, p, gs in cases_spec(R_, u, s)])
    ok = all(x['cert'] is not None for d in doms for x in d)
    res[str(u)] = dict(kind=kind, specs=[list(s) for s in specs], doms=doms, ok=ok, sec=round(time.time() - t0, 2))
    print(u, kind, ok, res[str(u)]['sec'], flush=True)
    json.dump(res, open(out, 'w'))
