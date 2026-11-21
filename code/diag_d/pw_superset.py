# (B) with the similarity sets replaced by the explicit superset  {|G| <= P, |G| + |V1| + |V2| <= 2P - 1}  (12 vertices), both for
# all words (svert) and for all-C0 words (svert2[0]).  By concavity of  lead - sum c_i |g_i|  in each similarity separately, (B) on
# these vertices implies (B) for all generators of kinds b, c, d, e.  Box: the closed form of Lemma 117 signed.
import sys, os, collections
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import numpy as np, ksp_risej_dec2 as D
A, B = D.A, D.B
def sup(seg):
    if not seg: return [(1.0, 0.0, 0.0)]
    P = float(np.prod([v + 1 for v in seg])); out = []
    for s in (1, -1):
        for t in (1, -1):
            out += [(s * P, t * (P - 1), 0.0), (s * P, 0.0, t * (P - 1))]
        out += [(0.0, s * (2 * P - 1), 0.0), (0.0, 0.0, s * (2 * P - 1))]
    return out
def sup2(seg, c0=False):     # conv( two alternating words  U  {|G| <= rP, |G|+|V|_1 <= 2P-1} ),  r = max n/(n+1) over the segment
    if not seg: return [(1.0, 0.0, 0.0)]
    P = float(np.prod([v + 1 for v in seg])); r = max(((v - 1) if c0 else v) / (v + 1) for v in seg); out = []
    for ph in (0, 1):
        G, V = 1.0, np.zeros(2)
        for t, nn in enumerate(seg):
            v = np.array([0.0, -nn]) if (t + ph) % 2 == 0 else np.array([-nn, 0.0]); G, V = -(nn + 1) * G, -(nn + 1) * V + v
        out.append((G, V[0], V[1]))
    for s in (1, -1):
        for t in (1, -1):
            out += [(s * r * P, t * (2 * P - 1 - r * P), 0.0), (s * r * P, 0.0, t * (2 * P - 1 - r * P))]
        out += [(0.0, s * (2 * P - 1), 0.0), (0.0, 0.0, s * (2 * P - 1))]
    return out
def sup3(seg, c0=False):   # conv( alternating words, words with ONE non-carrier letter (carriers elsewhere, free phases), Q(rho2) ),
    # rho2 = P max_{i<k} r_i r_k (two or more non-carriers), r = n/(n+1) (C0 words: (n-1)/(n+1)); Q(rho) = {|G| <= rho, l1 <= 2P-1}
    import itertools
    if not seg: return [(1.0, 0.0, 0.0)]
    P = float(np.prod([v + 1 for v in seg])); out = set()
    LL = [(nm, g, a, b) for nm, g, a, b in D.SH.LETS if (nm[:2] == "C0") or not c0]
    for pos in range(-1, len(seg)):
        for ph1 in (0, 1):
            for ph2 in (0, 1):
                for let in (LL if pos >= 0 else [None]):
                    G, V = 1.0, np.zeros(2); par = 0
                    for t, nn in enumerate(seg):
                        if t == pos:
                            nm, g, a, b = let
                            if nm in ("C0:10/00", "C0:10/01"): G = None; break
                            gg = g(nn); G, V = gg * G, gg * V + np.array([a(nn), b(nn)]); par = 0; continue
                        ph = ((ph1 if t < pos or pos < 0 else ph2) + par) % 2; par += 1
                        v = np.array([0.0, -nn]) if ph == 0 else np.array([-nn, 0.0]); G, V = -(nn + 1) * G, -(nn + 1) * V + v
                    if G is not None: out.add((round(G, 6), round(V[0], 6), round(V[1], 6)))
    out = list(out)
    if len(seg) >= 2:
        r = [((v - 1) if c0 else v) / (v + 1) for v in seg]; rho = P * max(r[i] * r[k] for i in range(len(seg)) for k in range(i + 1, len(seg)))
        for s_ in (1, -1):
            for t in (1, -1): out += [(s_ * rho, t * (2 * P - 1 - rho), 0.0), (s_ * rho, 0.0, t * (2 * P - 1 - rho))]
            out += [(0.0, s_ * (2 * P - 1), 0.0), (0.0, 0.0, s_ * (2 * P - 1))]
    return out
if os.environ.get("SUPERSET") == "3":
    D.svert = sup3; D.svert2 = lambda seg: (sup3(seg, c0=True), [])
if os.environ.get("SUPERSET") == "2":
    D.svert = sup2; D.svert2 = lambda seg: (sup2(seg, c0=True), [])
if os.environ.get("SUPERSET", "1") == "1" or os.environ.get("SUPERSET") is None:
    D.svert = sup; D.svert2 = lambda seg: (sup(seg), [])
ns = [int(v) for v in _a[1].split(",")]; j = int(_a[2]); L = len(ns) - 1; Wv = A.wstar(ns) * float(os.environ.get("FAC", "1"))
cols = np.zeros((len(B.GEN2F), 9))
for c, ents in enumerate(B.GEN2F):
    for jj, f in ents: cols[c, jj] = f(ns[L], Wv)
D.RAW = True; Gm = D.chat(ns, Wv, j, cols); lab = list(D.LAB)
Xp = ns[0] + 1
for t in range(1, j): Xp = (ns[t] + 1) * Xp + (ns[t] if t % 2 else 0)
Xv = (ns[j] + 1) * Xp + (ns[j] if j % 2 else 0)
dl = 2 * (ns[j] + 1) * Xp / (Wv + 1); dP = 2 * dl
big, sml = Xv * (1 + dl), (Xv - (1 if j % 2 == 1 else 0)) * (1 + dl)
R = {2: (-big, sml), 1: (-sml / (Wv + 1), big / (Wv + 1)), 3: (-sml / (Wv + 1), big / (Wv + 1)), 5: (-sml, big),
     6: (-dP / (Wv + 1), (1 + dP) / (Wv + 1)), 7: (-(1 + dP) / (Wv + 1), dP / (Wv + 1))}
BLK = {0: (1, 2), 4: (3, 5), 8: (6, 7)}
st = collections.Counter(); worst = {}; ex = []
for i, g in enumerate(Gm):
    if np.abs(g).max() == 0: continue
    lb = lab[i]; k = lb if lb == 'a' else lb[0]
    if k == 'a': continue
    if os.environ.get('SKIPALT') and k in ('b', 'c'):
        segw = ns[j + 1:L]; alts = []
        for ph in (0, 1):
            G_, V_ = 1.0, np.zeros(2)
            for t_, nn in enumerate(segw):
                v_ = np.array([0.0, -nn]) if (t_ + ph) % 2 == 0 else np.array([-nn, 0.0]); G_, V_ = -(nn + 1) * G_, -(nn + 1) * V_ + v_
            alts.append((round(G_, 6), round(V_[0], 6), round(V_[1], 6)))
        if tuple(round(float(x), 6) for x in lb[1:4]) in alts: continue
    m = 9
    for lead, cs in BLK.items():
        need = sum((-R[c][0] if g[c] >= 0 else R[c][1]) * abs(g[c]) for c in cs)
        if need == 0 and g[lead] >= 0: continue
        m = min(m, (g[lead] - need) / max(need, 1e-300))
    ok = m >= -1e-12; st[(k, ok)] += 1; worst[k] = min(worst.get(k, 9), m)
    if not ok and len(ex) < 4: ex.append((str(lb)[:80], round(float(m), 4)))
print(f"n = {ns}, j = {j}, W = {Wv:.1f}: superset vertices -> (kind, ok): {dict(st)}; min margin {({k: round(float(v), 4) for k, v in worst.items()})}")
print("   examples:", ex)
