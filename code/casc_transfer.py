"""Express the critical linear forms of the one-phosphatase T-tier path as affine transfer products:
v_0 = n0 + s_0,  v_t = (n_t + e_t) v_{t-1} + c_t n_t + s_t (t = 1..T-1),  K = v_{T-1};  e in {0,1}, c in {-1,0,1,2}, s in {-2,-1,0}.
Lists all minimal-|s| representations (numeric match at random points, then exact)."""
import itertools, random, sympy as sp
def forms(T):
    n = sp.symbols(f"n0:{T}")
    if T == 3:
        n0, n1, n2 = n
        F = {"F1": (n2+1)*((n0+1)*(n1+1)-2), "F2": (n2+1)*(n1*(n0+2)-1), "F3": n2*((n0+2)*(n1+1)-2)-1, "F4": n2*((n0+2)*n1+2)-1}
    if T == 4:
        n0, n1, n2, n3 = n
        F = {"H1": (n3+1)*((n2+1)*((n0+2)*n1+1)-2), "H2": n3*((n0+2)*(n1+1)*(n2+1)-2*n2)-1, "H4": (n3+1)*(n2*((n0+2)*(n1+1)-2)-1),
             "H5": (n3+1)*(n2*((n0+2)*n1+2)-1), "H6": n3*((n0+2)*n1*(n2+1)+2*n2)-1}
    if T == 5:
        n0, n1, n2, n3, n4 = n; L = {f"n{i}": n[i] for i in range(5)}
        S = {"D": "(n4+1)*(n0*(n1+1)*(n2+1)*(n3+1) + n1*(n2+1)*(n3+1) - n2*(n3+1) + n3 - 1)",
             "12859": "n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n2*n4 + n0*n1*n2 + n0*n1*n3*n4 + n0*n1*n3 + n0*n1*n4 + n0*n1 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n2*n4 + 2*n1*n2 + 2*n1*n3*n4 + 2*n1*n3 + 2*n1*n4 + 2*n1 - n2*n3*n4 - n2*n3 - n2*n4 - n2 + n3*n4 + n3 - n4 - 1",
             "13238": "n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n3*n4 + n0*n1*n3 + n0*n2*n3*n4 + n0*n2*n3 + n0*n3*n4 + n0*n3 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n3*n4 + 2*n1*n3 + 2*n3*n4 + 2*n3 - n4 - 1",
             "13251": "n0*n1*n2*n3*n4 + n0*n1*n2*n4 + n0*n1*n3*n4 + n0*n1*n4 + n0*n2*n3*n4 + n0*n2*n4 + n0*n3*n4 + n0*n4 + 2*n1*n2*n3*n4 + 2*n1*n2*n4 + 2*n1*n3*n4 + 2*n1*n4 + 2*n3*n4 - 1",
             "13531": "n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n2*n4 + n0*n1*n2 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n2*n4 + 2*n1*n2 + 2*n2*n3*n4 + 2*n2*n3 + 2*n2*n4 + 2*n2 + n3*n4 + n3 - n4 - 1",
             "13171": "n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n2*n4 + n0*n1*n2 + n0*n2*n3*n4 + n0*n2*n3 + n0*n2*n4 + n0*n2 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n2*n4 + 2*n1*n2 + n3*n4 + n3 - n4 - 1",
             "13631": "n0*n1*n2*n3*n4 + n0*n1*n2*n4 + n0*n1*n3*n4 + n0*n1*n4 + 2*n1*n2*n3*n4 + 2*n1*n2*n4 + 2*n1*n3*n4 + 2*n1*n4 + 2*n2*n3*n4 + 2*n2*n4 + 2*n4 - 1",
             "K8": "(n4+1)*(n3*((n0+2)*n1*(n2+1)+2*n2)-1)"}
        F = {k: sp.sympify(v, locals=L) for k, v in S.items()}
    return n, {k: sp.expand(v) for k, v in F.items()}
STEP = [(e, c, s) for e in (0, 1) for c in (-1, 0, 1, 2) for s in (-2, -1, 0)]
def name(e, c, s): return f"({'n+1' if e else 'n'})v{'+' if c >= 0 else '-'}{abs(c)}n{'' if s == 0 else str(s)}".replace("+0n", "").replace("v+1n", "v+n").replace("v-1n", "v-n")
if __name__ == "__main__":
    random.seed(1)
    for T in (3, 4, 5):
        n, F = forms(T); pts = [[random.randint(2, 40) for _ in range(T)] for _ in range(3)]
        tgt = {k: [int(v.subs(dict(zip(n, p)))) for p in pts] for k, v in F.items()}
        hits = {k: [] for k in F}
        for s0 in (-2, -1, 0):
            for word in itertools.product(STEP, repeat=T - 1):
                vals = []
                for p in pts:
                    v = p[0] + s0
                    for t, (e, c, s) in enumerate(word, 1): v = (p[t] + e) * v + c * p[t] + s
                    vals.append(v)
                for k, tv in tgt.items():
                    if vals == tv: hits[k].append((s0, word))
        print(f"T = {T}")
        for k, hs in hits.items():
            hs.sort(key=lambda h: (sum(abs(x[2]) for x in h[1]) + abs(h[0]), sum(x[2] != 0 for x in h[1])))
            print(f"  {k}: {len(hs)} words; e.g.", [f"n0{h[0] if h[0] else ''} | " + " ; ".join(name(*x) for x in h[1]) for h in hs[:3]])
