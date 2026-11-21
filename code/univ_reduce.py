"""Reduce every universal formula (univ_formulas.pkl) to chain configurations.

A configuration places the formula's upstream species (A at nodes, EA/PA on rungs; an EA and a PA may share a rung)
and downstream species (B at nodes, KB/PB on rungs) in an order along their chains.  Free rungs between consecutive
items form segments j of length L_j with sum S_j in [-L_j, L_j]; host rungs keep (Delta, alpha, beta) in the 9-vertex
set.  Positions: walk from node 0 (position 0); kappa = position of node n_up.
Minimum segment lengths: node->node 1, end after an upstream node 1 (A indices <= n-1), everything else 0.
Output (pickle): list of dicts {pattern, config, G (sympy in W, host vars, S_j), segs [(chain, minL)], hosts}.
Also checks multi-affinity: degree <= 1 in each S_j and total degree <= 1 in each host triple."""
import pickle, itertools, sympy as sp
from univ_coef import W, kap, pos, TYPES
UP = ("A", "EA", "PA"); DN = ("B", "KB", "PB")
NODE = {"A", "B"}

def item_sets(species):
    """yield lists of items; an item is ('node', [sp]) or ('rung', [sp...]) with <=1 of each rung type (E/K-complex, P-complex)."""
    nodes = [s for s in species if s[0] in NODE]
    ecx = [s for s in species if s[0] in ("EA", "KB")]; pcx = [s for s in species if s[0] in ("PA", "PB")]
    # pair some e-complexes with p-complexes on a shared rung
    for k in range(min(len(ecx), len(pcx)) + 1):
        for es in itertools.combinations(ecx, k):
            for ps in itertools.permutations(pcx, k):
                pairs = [("rung", [e, p]) for e, p in zip(es, ps)]
                singles = [("rung", [e]) for e in ecx if e not in es] + [("rung", [p]) for p in pcx if p not in ps]
                yield [("node", [s]) for s in nodes] + pairs + singles

def orders(items):
    seen = set()
    for perm in itertools.permutations(items):
        key = tuple((t, tuple(map(str, s))) for t, s in perm)
        if key in seen: continue
        seen.add(key); yield list(perm)

def walk(order, chain, tag, upstream):
    """returns positions dict, segment list [(Ssym, minL)], host list [(D, al, be)], end position."""
    posd = {}; segs = []; hosts = []; cur = sp.Integer(0); prev = "start"
    for idx, (t, sps) in enumerate(order + [("end", [])]):
        if prev == "start": minL = 0
        elif prev == "node" and t == "node": minL = 1
        elif prev == "node" and t == "end": minL = 1 if upstream else 0
        else: minL = 0
        S = sp.Symbol(f"S{tag}{idx}"); segs.append((S, minL)); cur = cur + S
        if t == "node":
            posd[sps[0]] = cur
        elif t == "rung":
            h = len(hosts); D, al, be = sp.symbols(f"D{tag}{h} al{tag}{h} be{tag}{h}"); hosts.append((D, al, be))
            for s in sps: posd[s] = cur + (al if s[0] in ("EA", "KB") else be)
            cur = cur + D
        prev = t
    return posd, segs, hosts, cur

def configs(pattern):
    species = sorted({v for v in pattern if isinstance(v, tuple)}, key=str)
    up = [s for s in species if s[0] in UP]; dn = [s for s in species if s[0] in DN]
    for iu in item_sets(up):
        for ou in orders(iu):
            for idn in item_sets(dn):
                for od in orders(idn):
                    yield ou, od

if __name__ == "__main__":
    F = pickle.load(open("univ_formulas.pkl", "rb")); out = []; nonaff = 0
    for pat, cstr in F:
        loc = {"W": W, "kappa": kap}
        for v in pat:
            if isinstance(v, tuple): loc[str(pos(v))] = pos(v)
        c = sp.sympify(cstr, locals=loc)
        for ou, od in configs(pat):
            pu, su, hu, ku = walk(ou, "u", "u", True); pd, sd, hd, _ = walk(od, "d", "d", False)
            sub = {kap: ku}
            for s, x in list(pu.items()) + list(pd.items()): sub[pos(s)] = x
            G = sp.expand(c.subs(sub, simultaneous=True))
            P = sp.Poly(G, *[S for S, _ in su + sd], *[v for h in hu + hd for v in h])
            ok = True
            for mon in P.monoms():
                k = 0
                for S, _ in su + sd:
                    if mon[k] > 1: ok = False
                    k += 1
                for h in hu + hd:
                    if sum(mon[k:k + 3]) > 1: ok = False
                    k += 3
            nonaff += (not ok)
            out.append(dict(pattern=pat, up=[(t, [str(s) for s in x]) for t, x in ou], dn=[(t, [str(s) for s in x]) for t, x in od],
                            G=str(G), segs=[(str(S), m, ch) for ch, lst in (("u", su), ("d", sd)) for S, m in lst],
                            hosts=[(tuple(map(str, h)), ch) for ch, lst in (("u", hu), ("d", hd)) for h in lst], affine=ok))
    print("configurations:", len(out), " non-multi-affine:", nonaff)
    pickle.dump(out, open("univ_configs.pkl", "wb"))
