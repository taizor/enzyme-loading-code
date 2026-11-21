"""General form of Theorem 86 for tails with rows of the first-family type (Theorem 100), checked symbolically.
For a tail r (or its mirror S r) with  s_U = (-A, B),  A > B > 0  on the domain b, c >= 1, W >= 4b(c+2) - 1:
 (X)  words that stop with an X letter below alternating carriers cost at most max_tau (X_tau A + Z_tau B) (Lemma 85);
      given Q_tau >= 0, i.e. (b+1)(X_tau x + Z_tau z) <= z^2 - b x, it is enough to test the vertices of that triangle:
        s_f >= 0,   s_f (b+1) x >= A (z^2 - b x),   s_f (b+1) z >= B (z^2 - b x).
 (E)  words with an entering letter (C1 or a first letter C0; FC or a first letter FC):
      value >= s_f - h(A, -B) + K term;   h(A, -B) <= X A + Z B (Lemma 82), tested at the vertices of the triangle
      X, Z >= 0, b (X x + Z z) <= z (z - b)  (Q_{L-1} >= 0);   K term >= E1 - |s_c|,  E1 = k_1 (W - m - 1) - |k_2| (m + 1) >= 0,
      m = 2 Pi - 2 <= 2(W+1)/kappa - 2;  the same for the P row (p_2 in the role of k_1).
      (Two earlier versions failed: h <= m |s_U|_1 fails for II' at b = c = 1, W = 11; putting m + 1 = X + Z into the
      triangle loses the bound on Pi and fails even for II.)
All tests by the coefficient test of ksp_uhull_sym.py.  Usage: ksp_f1_gen.py"""
import pickle, collections, sympy as sp
import ksp_uhull as H
from ksp_uhull_sym import sgn
from ksp_c2_sym import kap
W, b, c = H.W_, H.b_, H.c_; z = W + 1; x = (c + 1) * (W + 2) - 1; perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]
pos = lambda e: sgn(sp.expand(e)) in (0, 1)
def general(r):
    sf, u1, u2 = r[0], r[1], r[2]; A, B = -u1, u2
    if not (sgn(sp.expand(A - B)) == 1 and sgn(B) == 1): return "form"
    if not (pos(sf) and pos(sf * (b + 1) * x - A * (z * z - b * x)) and pos(sf * (b + 1) * z - B * (z * z - b * x))): return "X"
    # (E): U part by Lemma 82, h(A, -B) <= X A + Z B, tested on the triangle X, Z >= 0, b (X x + Z z) <= z (z - b) (Q_{L-1} >= 0);
    #      K term with m = 2 Pi - 2 <= 2 (W+1)/kappa - 2:  E1 = k_1 (W - m - 1) - |k_2| (m + 1) >= 0.
    mk = 2 * (W + 1) - 2 * kap                                  # kappa m
    for (sc, k1, k2) in ((r[3], r[4], r[5]), (r[6], r[8], r[7])):
        if not pos(k1): return "E"
        for s2 in (1, -1):
            E1 = k1 * (kap * W - mk - kap) - s2 * k2 * (mk + kap)          # kappa E1
            if not pos(E1): return "E"
            for (Xv, Zv, den) in ((0, 0, 1), (z * (z - b), 0, b * x), (0, z - b, b)):       # vertex = (Xv, Zv)/den
                for s3 in (1, -1):
                    if not pos(den * (kap * sf + E1 - s3 * kap * sc) - kap * (Xv * A + Zv * B)): return "E"
    return "ok"
if __name__ == "__main__":
    tails = pickle.load(open("ksp_alltails.pkl", "rb")); d = pickle.load(open("ksp_f1_sym.pkl", "rb")); op = set(d["open"]); f1 = {}
    for rn, ln, k, r in tails:
        if k in H.F1 and any(e != 0 for e in r): f1.setdefault(tuple(r), (rn, ln))
    res = collections.Counter(); special = {("C0+C1:10/01/00", "C0+FC:10/01"): "II'", ("C0+FC:10/01/01", "C0+C1:10/00"): "II"}
    for r, who in f1.items():
        out = general(list(r))
        if out != "ok":
            o2 = general([r[p] for p in perm]); out = "ok (mirror)" if o2 == "ok" else out + "/" + o2
        tag = "open" if who in op else "certified before"
        res[(tag, out.startswith("ok"))] += 1
        if who in op or who in special or out.startswith("ok"): print(who, special.get(who, ""), tag, "->", out, flush=True)
    print(dict(res))
