"""(C1) for the hull vertices of the U parts of the class rising at L-2 (ksp_uhull2.pkl), separately for even and odd T,
from the forms written as linear constraints on the coefficients X', Z' of beta_{L-3} = X' x + Z' z:
   X = (a+1) X' + a [T even],  Z = (a+1) Z' + a [T odd],  Pi = (a+1) Pi',  2 Pi' = X' + Z' + 1,  X' >= Z' + 1, Z' >= 0,
   c2 = c_{L-2} = x (T even) or z (T odd);  each Q_j(W) >= 0 reads  alpha_j X' + gamma_j Z' <= rho_j:
   L-2:  alpha = (b+1) a x,  gamma = (b+1) a z,  rho = z^2 - b x - (b+1) a c2
   L-1:  alpha = b(a+1) x,   gamma = b(a+1) z,   rho = z(z - b) - a b c2 (T even), z^2 - b x - a b c2 (T odd)
         (Q_{L-1} = z(z - b) - b beta_{L-2} for even T and z^2 - b x - b beta_{L-2} for odd T)
   L, odd T  (Q_L = z^2 - (b + (b+1)X)(cz + c) - (b+1) Z z):
         alpha = (b+1)(a+1) c (z+1),  gamma = (b+1)(a+1) z,  rho = z^2 - b c (z+1) - (b+1) a z
   L, even T (beta_L = c(b+1)X + Z + c, beta_L - delta_L = Z c(b-1) + 2bc(X - Pi) + bc):
         alpha = (a+1) c ((b+1) z + b),  gamma = (a+1)(z - c),  rho = z^2 - z c((b+1) a + 1) - a b c
 Bound for h_{L-3}(u), u = -s_U, at the cut t = L-3 (smaller side: + when t is odd):
   mixed signs, after the exchange |u_1| >= |u_2|:  X' |u_1| + Z' |u_2|, minus (|u_1| - |u_2|) on the smaller side;
   same signs, M = max|u_i|:  X' M, minus M on the smaller side.   (Lemma 82's claim, Lemma 94(b), proof of Prop. 96.)
   If a sign or the order of |u_1|, |u_2| is not fixed on the domain, the larger side is used with both possibilities.
 f(X', Z') = s_f - bound is linear and decreasing; on the triangle {X' >= Z' + 1, Z' >= 0, constraint} it is enough to
 check the vertices (rho/alpha, 0) and ((rho + gamma)/(alpha + gamma), (rho - alpha)/(alpha + gamma)).  Constraints tried:
 each single form, then lam * form_j + (1 - lam) * form_k for lam in a few fixed values.
Domain: W >= 2 kappa (a+1) - 1.   Usage: ksp_uvert3_sym.py [check N]"""
import sys, pickle, itertools
import ksp_fl as F
a, b, c, W = F.a, F.b, F.c, F.W
kap = b * (c + 2); D0 = F.domain(2 * kap * (a + 1)); D = D0; z = W + 1; x = (c + 1) * (W + 2) - 1; one = a ** 0
def domains(even):
    """lower bounds z >= z0 implied by each form at the smallest (X', Z'): (2, 1) for even T (T = 4 has L - 3 = 0),
    (5, 2) for odd T (then T >= 5, L - 3 >= 1, X' >= Pi' + 1 >= 5, X' - Z' >= 3, Z' >= 2); rho >= X' alpha + Z' gamma,
    a quadratic z^2 >= B z + C with B, C >= 0, gives z >= B."""
    if even: return {"L-2": (c + 1) * (b + 3 * a * (b + 1)) + a * (b + 1), "L-1": b * (a + 2) + (c + 1) * b * (3 * a + 2),
                     "L": c * ((b + 1) * a + 1) + 2 * (a + 1) * c * (b + 1) + a + 1}
    return {"L-2": (c + 1) * (b + 5 * a * (b + 1)) + 3 * a * (b + 1), "L-1": (c + 1) * b * (5 * a + 6) + b * (3 * a + 2),
            "L": b * c + (b + 1) * a + 5 * (b + 1) * (a + 1) * c + 2 * (b + 1) * (a + 1)}
REG = {True: (1, 1), False: (3, 2)}
SPROC = False                                  # S-procedure (ksp_fl.pos_sproc) on a case of unknown sign: available, not needed
def forms(even):
    c2 = x if even else z
    out = {"L-2": ((b + 1) * a * x, (b + 1) * a * z, z * z - b * x - (b + 1) * a * c2),
           "L-1": (b * (a + 1) * x, b * (a + 1) * z, (z * (z - b) if even else z * z - b * x) - a * b * c2)}
    if even: out["L"] = ((a + 1) * c * ((b + 1) * z + b), (a + 1) * (z - c), z * z - z * c * ((b + 1) * a + 1) - a * b * c)
    else: out["L"] = ((b + 1) * (a + 1) * c * (z + 1), (b + 1) * (a + 1) * z, z * z - b * c * (z + 1) - (b + 1) * a * z)
    return out
def bounds(u1, u2, small_plus, s1=None, s2=None, reg=None):
    """list of (p, q, r, region): h <= p X' + q Z' + r on the case where the region polynomial is >= 0 (None: always).
    Signs of unknown sign are split into the two cases u_i >= 0 and u_i <= 0 (S-procedure, ksp_fl.pos_sproc)."""
    if s1 is None: s1 = F.sgn(u1, D)
    if s2 is None: s2 = F.sgn(u2, D)
    if s1 is None and s2 is None:              # both unknown: crude, larger side, both orders and both signs
        out = []
        for v1 in (u1, -u1):
            for v2 in (u2, -u2): out += [(v1, v2, 0 * a, None), (v2, v1, 0 * a, None)]
        return out
    if s1 is None: return bounds(u1, u2, small_plus, 1, s2, u1) + bounds(u1, u2, small_plus, -1, s2, -u1)
    if s2 is None: return bounds(u1, u2, small_plus, s1, 1, u2) + bounds(u1, u2, small_plus, s1, -1, -u2)
    if s1 == 0 and s2 == 0: return [(0 * a, 0 * a, 0 * a, reg)]
    A1, A2 = s1 * u1, s2 * u2                  # absolute values on the case
    o = F.sgn(A1 - A2, D)
    if s1 * s2 > 0:                            # same sign: X' M, minus M on the smaller side
        plus = s1 > 0; small = plus == small_plus
        Ms = [A1] if o in (0, 1) else [A2] if o == -1 else [A1, A2]
        return [(m_, 0 * a, -m_ if small else 0 * a, reg) for m_ in Ms]
    if o is None: return [(A1, A2, 0 * a, reg), (A2, A1, 0 * a, reg)]
    if o == -1: A1, A2, s1, s2 = A2, A1, s2, s1
    plus = s1 > 0; small = plus == small_plus  # mixed (or one zero): u = (x8, -z8) up to sign and exchange
    return [(A1, A2, -(A1 - A2) if small else 0 * a, reg)]
LAMS = [(1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (1, 8), (7, 8)]
SPLITS = [None] + [((i, "eq", 1), (i, "ge", 2)) for i in range(3)] + [((i, "eq", 1), (i, "eq", 2), (i, "ge", 3)) for i in range(3)] + [((i, "eq", 1), (i, "eq", 2), (i, "eq", 3), (i, "ge", 4)) for i in range(3)]
def test_vertex(u, even, bfun=None, sfs=None):
    """bfun(u1, u2, small_plus) -> list of (p, q, r) bounds (default: bounds); sfs: list of polys that must each satisfy
    sf - bound >= 0 (default [u[0]]), with the bounds scaled by the common factor sfs_scale if given as (list, scale)."""
    """returns a description of the certificate, or None.  Tries: a constraint (single form or fixed convex combination),
    a domain z >= z0 (base or implied by one form), and if needed a split of the domain at a = 1, b = 1 or c = 1."""
    global D
    sf, u1, u2 = u[0], -u[1], -u[2]; small_plus = not even      # t = L-3 is odd exactly when T is odd
    bfun = bfun or bounds; sfl, scale = (sfs if sfs is not None else ([sf], a ** 0))
    fm = forms(even); cons = list(fm.items())
    cands = [(k, v) for k, v in cons]
    for (k1, v1), (k2, v2) in itertools.combinations(cons, 2):
        for (n_, d_) in LAMS:
            for (m1, m2) in ((n_, d_ - n_), (d_ - n_, n_)):
                cands.append((f"{m1}/{d_} {k1} + {m2}/{d_} {k2}", tuple(m1 * e1 + m2 * e2 for e1, e2 in zip(v1, v2))))
    doms = [("base", 2 * kap * (a + 1))] + list(domains(even).items())
    def one(Dd):
        global D
        D = Dd; bl = bfun(u1, u2, small_plus)
        for k, (al, ga, rh) in cands:
            good = True
            for sfx in sfl:
                for bt in bl:
                    p, q, r = bt[:3]; reg = bt[3] if len(bt) > 3 else None
                    g_, zm = REG[even]
                    for (Xn, Zn, den) in ((rh - zm * ga, zm * al, al), (rh + g_ * ga, rh - g_ * al, al + ga)):
                        Pt = den * (sfx - scale * r) - scale * (p * Xn + q * Zn)
                        if F.pos(Pt, D): continue
                        if reg is not None and SPROC and F.pos_sproc(Pt, reg, D) is not None: continue
                        good = False; break
                    if not good: break
                if not good: break
            if good: return k
        return None
    for sp_ in SPLITS:
        parts = [None] if sp_ is None else list(sp_); desc = []
        for part in parts:
            got = None
            for dn, z0 in doms:
                k = one(F.domain_split(z0, part))
                if k: got = f"{k} [z >= z0({dn})" + ("" if part is None else f", {'abc'[part[0]]} {'=' if part[1] == 'eq' else '>='} {part[2]}") + "]"; break
            if not got: break
            desc.append(got)
        else:
            D = D0; return "; ".join(desc)
    D = D0; return None
def check(N):
    """numerical check of the three constraint formulas against ksp_rule.all_forms, with the true X', Z'"""
    import random, sympy as sp
    from ksp_rule import all_forms
    random.seed(4); bad = 0
    for _ in range(N):
        T = random.randint(4, 11); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 20]) for _ in range(T)]
        Xp, Zp = ns[0] + 1, ns[0]
        for t in range(1, L - 2): Xp, Zp = (ns[t] + 1) * Xp + (ns[t] if t % 2 else 0), (ns[t] + 1) * Zp + (0 if t % 2 else ns[t])
        Fm = all_forms([sp.Integer(v) for v in ns]); vals = (ns[L - 2], ns[L - 1], ns[L])
        for Wv in (7, 100, 12345):
            for k, (al, ga, rh) in forms(T % 2 == 0).items():
                j = {"L-2": L - 2, "L-1": L - 1, "L": L}[k]; Q = (Wv + 1) ** 2 - int(Fm[j][0]) * (Wv + 2) + int(Fm[j][1])
                e = lambda p: int(p(*vals, Wv))
                if e(rh) - e(al) * Xp - e(ga) * Zp != Q: bad += 1
    print(f"constraint formulas: {N} sizes x 3 W x 3 forms, mismatches {bad}")
if __name__ == "__main__" and len(sys.argv) > 1: check(int(sys.argv[2]))
elif __name__ == "__main__":
    d = pickle.load(open("ksp_uhull2.pkl", "rb")); tails = F.load()
    U = [[F.CTX.from_dict(x) for x in u] for u in d["U"]]
    res = {}
    for v in d["vert"]:
        nm = tails[d["tails_of"][v][0]][0][0]
        r = {par: test_vertex(U[v], par) for par in (True, False)}; res[v] = r
        print(v, nm, "even T:", r[True], "| odd T:", r[False], flush=True)
    pickle.dump(res, open("ksp_uvert3_sym.pkl", "wb"))
