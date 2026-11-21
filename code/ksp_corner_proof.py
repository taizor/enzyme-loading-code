"""Checks behind Theorem 68 (every form of Conjecture 64 is a corner vertex value, for every T).
(1) Background letters A (C0 at (n,0), kappa (0,n)) and B (kappa (0,0)) map the nine states
    U = {f, e1, e2}, K = {c, d1, d2}, P = {p, q1, q2} into themselves, block by block, with
    U: f->f 1, f->e_j -n, e_k->e_k -(n+1);  K, P: lead->lead -1, lead->second_j n, second_k->second_k W+n+1
    (j = 1 for A, 2 for B).  Generic symbols n, W.
(2) The middle X letters (4 placements) act on U only: f->f 1, f->e_j (+-n), e_k->e_k (+-n); K and P are killed.
(3) The prefix vectors (first one or two tiers) and suffix vectors (last two or three tiers) of the six word types.
(4) Every word type meets the background chain with U-part only on one side (prefix or suffix has no K, P overlap).
(5) Reduced evaluation (U-chain, Lemma B) of all canonical words equals all_forms(n) exactly, T = 3..Tmax, random sizes;
    and the 20-state words agree with the reduced evaluation for T <= 8 (ksp_corner_words.py).
(6) Telescoping identities (n_j pr(j+1,k-1) = pr(j,k-1) - pr(j+1,k-1)):
    S_{k-1}(k) := sum_{j<k, j = k-1 mod 2} n_j pr(j+1,k-1) = d_k (k even), Pi_k - d_k (k odd);
    S_k(k)     := sum_{j<k, j = k mod 2}   n_j pr(j+1,k-1) = Pi_k - d_k - 1 (k even), d_k - 1 (k odd).
Usage: ksp_corner_proof.py [Tmax]"""
import sys, random, collections, sympy as sp
import ksp_tletters as TL
from ksp_rule import all_forms
W, n, a, b, c, n0, n1 = sp.symbols("W n a b c n0 n1")
NM = {(0,0,1,0,0,1): "f", (0,0,1,1,0,0): "e1", (0,0,1,0,1,0): "e2", (1,0,0,0,0,1): "c", (1,0,0,1,0,0): "d1",
      (1,0,0,0,1,0): "d2", (0,1,0,0,0,1): "p", (0,1,0,1,0,0): "q1", (0,1,0,0,1,0): "q2"}
def mk(typ, nt, kap, items):
    opts = [TL.vecs(typ, k, tuple(x * nt for x in p), None if kap is None else tuple(x * nt for x in kap), W) for k, p in items]
    return TL.letter(typ, opts, W, keys=[str(i) for i in range(len(items))])
def restr(M): return {(NM[x], NM[y]): sp.expand(v) for (x, y), v in M.items() if x in NM and y in NM}
def chain(Ms, start=None, back=False):
    if back:
        r = {TL.FINAL: 1}
        for M in reversed(Ms):
            out = collections.defaultdict(lambda: 0)
            for (si, so), m in M.items():
                if so in r: out[si] += m * r[so]
            r = {k: sp.expand(v) for k, v in out.items() if sp.expand(v) != 0}
        return {NM.get(k, k): v for k, v in r.items()}
    v = {TL.INIT: 1}
    for M in Ms:
        out = collections.defaultdict(lambda: 0)
        for (si, so), m in M.items():
            if si in v: out[so] += v[si] * m
        v = {k: sp.expand(x) for k, x in out.items() if sp.expand(x) != 0}
    return {NM.get(k, k): x for k, x in v.items()}
ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print(f"  {name}: {'ok' if cond else 'FAIL'}")
h = W + n + 1
print("(1) background letters")
for nmA, kap, j in (("A", (0, 1), "1"), ("B", (0, 0), "2")):
    M = mk("mid", n, kap, [("C0", (1, 0))])
    exp = {("f","f"): 1, ("f","e"+j): -n, ("e1","e1"): -n-1, ("e2","e2"): -n-1,
           ("c","c"): -1, ("c","d"+j): n, ("d1","d1"): h, ("d2","d2"): h, ("p","p"): -1, ("p","q"+j): n, ("q1","q1"): h, ("q2","q2"): h}
    leaks = [k for k in M if k[0] in NM and k[1] not in NM]
    check(f"{nmA} restricted to the nine states as stated, no leak", restr(M) == {k: sp.expand(v) for k, v in exp.items()} and not leaks)
print("(2) middle X letters")
for kap, x, s, j in (((1,0),(0,1),1,"1"), ((1,0),(0,0),1,"2"), ((0,1),(1,0),-1,"1"), ((0,0),(1,0),-1,"2")):
    M = mk("mid", n, kap, [("X", x)])
    exp = {("f","f"): 1, ("f","e"+j): s*n, ("e1","e1"): s*n, ("e2","e2"): s*n}
    check(f"X kappa {kap} x {x}: U only, sign {s:+d}, f->e{j}", restr(M) == exp)
print("(3) prefix and suffix vectors (a = n_{L-2}, b = n_{L-1}, c = n_L)")
AL = (c + 1) * (W + 2) - 1
pre = {"G0": chain([mk("first", n0, (0,), [("C0", (1,))])]),
       "X0e": chain([mk("first", n0, (0,), [("X", (1,))])]), "X0o": chain([mk("first", n0, (1,), [("X", (0,))])]),
       "F0": chain([mk("first", n0, (1,), [("FC", (0,))])]),
       "F01": chain([mk("first", n0, (1,), [("FC", (0,))]), mk("mid", n1, (1, 0), [("FC", (0, 0))])])}
suf = {"II": chain([mk("mid", b, (0,1), [("C0",(1,0)),("FC",(0,1))]), mk("last", c, None, [("C0",(1,0)),("C1",(0,0))])], back=True),
       "Ie": chain([mk("mid", b, (1,0), [("X",(0,0)),("FC",(1,0))]), mk("last", c, None, [("C0",(1,0)),("C1",(0,0))])], back=True),
       "Io": chain([mk("mid", b, (0,1), [("X",(1,0)),("FC",(0,1))]), mk("last", c, None, [("C0",(1,0)),("C1",(0,0))])], back=True),
       "III": chain([mk("mid", b, (0,0), [("C0",(1,0)),("C1",(0,0))]), mk("last", c, None, [("C0",(1,0)),("FC",(0,1))])], back=True),
       "IV": chain([mk("mid", b, (0,1), [("C0",(1,0)),("FC",(0,1))]), mk("last", c, None, [("X",(1,0)),("C1",(0,0))])], back=True),
       "V": chain([mk("mid", a, (0,0), [("C0",(1,0)),("C1",(0,0))]), mk("mid", b, (0,1), [("C0",(1,0))]),
                   mk("last", c, None, [("FC",(1,0)),("X",(0,0))])], back=True),
       "VI": chain([mk("mid", b, (0,0), [("C0",(1,0)),("C1",(0,0))]), mk("last", c, None, [("FC",(0,1)),("X",(1,0))])], back=True)}
U = lambda v: {k: sp.factor(v[k]) for k in ("f", "e1", "e2") if k in v}
EXP_U = {"G0": (1, n0 + 1, -n0), "X0e": (1, n0, -n0), "X0o": (1, -n0, n0), "F0": (1, -n0, n0 + 1), "F01": (1, -n0*n1, n0*n1 + 2*n1 + 1),
         "II": ((W+1)**2 - b*AL, -(b+1)*AL, (b+1)*(W+1)), "Ie": ((W+1)*(W+1-b), b*AL, -b*(W+1)),
         "Io": ((W+1)**2 - b*AL, -b*AL, b*(W+1)), "III": ((W+1)**2 - b*AL, (b+1)*(W+1), -(b+1)*AL),
         "IV": ((W+1)**2 - b*c*(W+2), -c*(W+2)*(b+1), (W+1)*(b+1)),
         "V": ((W+1)**2 - (W+2)*c*(a*b+a+1) + c*(a+1), (a+1)*(W+1-c), -c*(a+1)*((b+1)*(W+2)-1)),
         "VI": ((W+1)**2 - b*c*(W+2), (W+1)*(b+1), -c*(W+2)*(b+1))}
for k, v in list(pre.items()) + list(suf.items()):
    got = tuple(sp.expand(v.get(s, 0)) for s in ("f", "e1", "e2")); want = tuple(sp.expand(x) for x in EXP_U[k])
    check(f"{k} U-part {EXP_U[k]}", got == want)
print("(4) no K/P overlap between prefix and suffix")
parts = lambda v: {("U" if s in ("f","e1","e2") else "K" if s in ("c","d1","d2") else "P" if s in ("p","q1","q2") else "other") for s in v}
for p_, s_ in (("X0e", "III"), ("X0o", "III"), ("G0", "Ie"), ("G0", "Io"), ("G0", "IV"), ("F0", "V"), ("F01", "VI")):
    ov = parts(pre[p_]) & parts(suf[s_])
    check(f"{p_} x {s_}: shared parts {sorted(ov)}", ov == {"U"})
check("other states absent from prefixes/suffixes", all("other" not in parts(v) for v in list(pre.values()) + list(suf.values())))
print("  (the general tier-i word meets K, P only through the X letter, which kills them: (2))")
# (5) reduced evaluation
def ueval(T, i, which, ns, Wv):
    """U-chain value of the canonical word (start corners of ksp_start_corners.py) at sizes ns."""
    L = T - 1
    def step(v, t, j):          # background letter at tier t, f -> e_j
        x, e1, e2 = v; m = ns[t]
        return (x, -(m+1)*e1 - (m*x if j == 1 else 0), -(m+1)*e2 - (m*x if j == 2 else 0))
    sub = lambda E, s: sp.expand(sp.sympify(E).subs({W: Wv, a: ns[L-2] if L >= 2 else 0, b: ns[L-1], c: ns[L], n0: ns[0], n1: ns[1] if T > 1 else 0}))
    def contract(v, key): S = [sub(x, None) for x in EXP_U[key]]; return S[0]*v[0] + S[1]*v[1] + S[2]*v[2]
    endA = lambda t: 1 if (L - 1 - t) % 2 == 0 else 2     # tier t is A iff L-1-t even (anchor (0,1) at L-1)
    if which == "mid":
        v = tuple(sub(x, None) for x in EXP_U["G0"])
        for t in range(1, i): v = step(v, t, 1 if t % 2 else 2)
        s = 1 if T % 2 == 0 else -1; j = 1 if i % 2 else 2; m = ns[i]
        v = (v[0], s*m*v[1] + (s*m*v[0] if j == 1 else 0), s*m*v[2] + (s*m*v[0] if j == 2 else 0))
        for t in range(i + 1, L - 1): v = step(v, t, endA(t))
        return contract(v, "II")
    if which == "zero":
        v = tuple(sub(x, None) for x in EXP_U["X0e" if T % 2 == 0 else "X0o"])
        for t in range(1, L - 1): v = step(v, t, 3 - endA(t))
        return contract(v, "III")
    if which == "lastodd":
        v = tuple(sub(x, None) for x in EXP_U["G0"])
        for t in range(1, L - 1): v = step(v, t, endA(t))
        return contract(v, "IV")
    if which == "lastmain":
        v = tuple(sub(x, None) for x in EXP_U["F0"])
        for t in range(1, L - 2): v = step(v, t, endA(t))
        return contract(v, "V")
    v = tuple(sub(x, None) for x in EXP_U["F01"])
    for t in range(2, L - 1): v = step(v, t, 3 - endA(t))
    return contract(v, "VI")
def ueval_I(T, ns, Wv):
    """i = L-1: the X letter sits in the suffix (Ie / Io); left chain G0, then A at odd tiers, up to tier L-2."""
    L = T - 1; v = (1, ns[0] + 1, -ns[0])
    for t in range(1, L - 1):
        m = ns[t]; j = 1 if t % 2 else 2; x, e1, e2 = v
        v = (x, -(m+1)*e1 - (m*x if j == 1 else 0), -(m+1)*e2 - (m*x if j == 2 else 0))
    S = [sp.expand(sp.sympify(x).subs({W: Wv, b: ns[L-1], c: ns[L]})) for x in EXP_U["Ie" if T % 2 == 0 else "Io"]]
    return S[0]*v[0] + S[1]*v[1] + S[2]*v[2]
Tmax = int(sys.argv[1]) if len(sys.argv) > 1 else 30
print(f"(5) reduced U-chain evaluation vs all_forms, T = 4..{Tmax}, 5 random size vectors each (exact integers)")
random.seed(11); bad = 0; cnt = 0
for T in range(4, Tmax + 1):
    L = T - 1
    for _ in range(5):
        ns = [random.randint(1, 12) for _ in range(T)]; Wv = random.randint(1, 10**6)
        F = all_forms([sp.Integer(x) for x in ns])
        want = [sp.expand((Wv + 1)**2 - bb * (Wv + 2) + dd) for bb, dd in F]
        got = [ueval(T, 0, "zero", ns, Wv)] + [ueval(T, i, "mid", ns, Wv) if i < L - 1 else ueval_I(T, ns, Wv) for i in range(1, L)]
        got += [ueval(T, L, "lastodd", ns, Wv)] if T % 2 == 1 else [ueval(T, L, "lastmain", ns, Wv), ueval(T, L, "lastextra", ns, Wv)]
        cnt += len(want); bad += sum(g != w for g, w in zip(got, want))
check(f"{cnt} values, mismatches {bad}", bad == 0)
print("(6) telescoping identities, k = 1..40 at random sizes")
badt = 0
for k in range(1, 41):
    ns = [random.randint(1, 9) for _ in range(k)]
    pr = lambda s, e: sp.prod([ns[u] + 1 for u in range(s, e + 1)]) if s <= e else 1
    d = 0; Pi = 1
    for j in range(k): d = (ns[j] + 1) * d + (-1) ** j; Pi *= ns[j] + 1
    s1 = sum(ns[j] * pr(j + 1, k - 1) for j in range(k) if (j - (k - 1)) % 2 == 0)
    s2 = sum(ns[j] * pr(j + 1, k - 1) for j in range(k) if (j - k) % 2 == 0)
    badt += (s1 != (d if k % 2 == 0 else Pi - d)) + (s2 != (Pi - d - 1 if k % 2 == 0 else d - 1))
check(f"telescoping identities, mismatches {badt}", badt == 0)
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
