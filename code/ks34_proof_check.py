"""Check the proof of Lemma 36 step by step against the full universal coefficient (kshare_univ.symbolic).
Proof model (coordinates U_0..U_L, K, plus F_i in the even family; the other F_t drop out with u_{F_t}):
  P_{-1} = e_K,  P_t = e_{U_t} + (kappa_t - 1) P_{t-1} (- kappa_t e_{F_i} on the target tier in the even family),
  rows: X_i = form(i, x_i); C(t) = e_{U_t} + c_t P_{t-1} (t = 0: P_{-1} = e_K); C(L,0) = e_{U_L} + c0_0 P_{L-1} + c0_1 e_K;
  the K complex of tier L: own row e_{U_L} + (c1_0 - 1) P_{L-1} + (c1_1 + 1) e_K, enzyme row e_K (factor W);
  F_i:X_i (even): own row e_{F_i} + form(i, f), enzyme row e_{F_i} (factor W).
  Claim 1: every other column choice has det[a] = 0, and the two (four) admissible ones have the same det[a] = +-1;
  Claim 2: hence F = det[rows with own + W * enzyme row] (multilinearity), computed here directly;
  Claim 3: this equals the closed form (ks34_closed.py) and the full universal coefficient.
Usage: ks34_proof_check.py Tmax_full Tmax_model"""
import sys, itertools, sympy as sp
W = sp.Symbol("W"); Y = sp.Symbol
def model(T, i, fam):
    L = T - 1; coords = [f"U{t}" for t in range(T)] + ["K"] + (["Fi"] if fam == "even" else []); n = len(coords)
    e = lambda c: sp.Matrix([1 if x == c else 0 for x in coords]).T
    P = {-1: e("K")}
    def form(t, y):                        # y: list of coordinates (1D: [y0]; last tier: [y0, y1])
        v = e(f"U{t}") + (y[0] - 1) * P[t - 1]
        if t == L: v = v + y[1] * e("K")
        if fam == "even" and t == i: v = v - sum(y) * e("Fi")
        return v
    rows = []; alt = []
    for t in range(L):
        k = Y(f"k{t}_0")
        P[t] = form(t, [k])
        if t == i: rows.append(form(t, [Y(f"x{t}_1_0")]))
        else: rows.append(e(f"U{t}") + Y(f"c0{t}_1_0") * P[t - 1])
    if i == L: rows.append(form(L, [Y(f"x{L}_1_0"), Y(f"x{L}_1_1")]))
    else: rows.append(e(f"U{L}") + Y(f"c0{L}_1_0") * P[L - 1] + Y(f"c0{L}_1_1") * e("K"))
    c1 = [Y(f"c1{L}_1_0"), Y(f"c1{L}_1_1")]
    own = e("K") + form(L, c1)
    rows.append(own + W * e("K"))
    if fam == "even":
        f = [Y(f"f{i}_1_0")] + ([Y(f"f{i}_1_1")] if i == L else [])
        rows.append(e("Fi") + form(i, f) + W * e("Fi"))
    M = sp.Matrix.vstack(*rows)
    return sp.expand(M.det(method="berkowitz"))
def adm(T, i, fam):
    """Claim 1: law vectors a of every column choice; nonzero det only for the admissible ones."""
    L = T - 1; coords = [f"U{t}" for t in range(T)] + ["K"] + (["Fi"] if fam == "even" else [])
    e = lambda *cs: [1 if x in cs else 0 for x in coords]
    vars_ = []
    for t in range(L):
        if t == i: vars_.append([("own", e(f"U{t}"))])
        elif t == 0: vars_.append([("own", e("U0", "K")), ("enz", e("K"))])
        else: vars_.append([("own", e(f"U{t}", f"U{t-1}")), ("enz", e(f"U{t-1}"))])
    if i == L: vars_.append([("own", e(f"U{L}"))])
    else: vars_.append([("own", e(f"U{L}", f"U{L-1}")), ("enz", e(f"U{L-1}"))])
    vars_.append([("own", e(f"U{L}", "K")), ("enz", e("K"))])          # K complex of the last tier
    if fam == "even": vars_.append([("own", e(f"U{i}", "Fi")), ("enz", e("Fi"))])
    nz = {}
    for ch in itertools.product(*vars_):
        d = sp.Matrix([v for _, v in ch]).det()
        if d != 0: nz[tuple(k for k, _ in ch)] = d
    free = {len(vars_) - 1} | ({len(vars_) - 2} if fam == "even" else set())
    ok = all(all(k[j] == "own" for j in range(len(k)) if j not in free) for k in nz) and len(set(nz.values())) == 1 \
        and len(nz) == 2 ** len(free)
    return ok
def closed(T, i, fam):
    L = T - 1; sg = (-1) ** (T + 1)
    if i < L:
        g = sp.prod([Y(f"c0{t}_1_0") - Y(f"k{t}_0") + 1 for t in range(L) if t != i])
        d0 = Y(f"c0{L}_1_0") - Y(f"c1{L}_1_0"); d1 = Y(f"c0{L}_1_1") - Y(f"c1{L}_1_1"); x, k = Y(f"x{i}_1_0"), Y(f"k{i}_0")
        if fam == "odd": return W + 1 - d1 + sg * (k - x) * g * (1 + d0)
        A, B = x - k, x - Y(f"f{i}_1_0")
        return (W + 1) * (W + 1 + B - sg * A * g * (1 + d0)) - d1 * (W + 1 + B)
    g = sp.prod([Y(f"c0{t}_1_0") - Y(f"k{t}_0") + 1 for t in range(L)])
    e0 = Y(f"x{L}_1_0") - Y(f"c1{L}_1_0"); e1 = Y(f"x{L}_1_1") - Y(f"c1{L}_1_1")
    if fam == "odd": return W + 1 - e1 - sg * e0 * g
    B0 = Y(f"x{L}_1_0") - Y(f"f{L}_1_0"); B1 = Y(f"x{L}_1_1") - Y(f"f{L}_1_1"); p = sg * g
    R = p * (B0 * e1 - e0 * B1) + B1 * (e0 + e1)
    return (W + 1) * (W + 1 + B0 + B1 - p * e0) - e1 * (W + 1 + B0 + B1) + R
if __name__ == "__main__":
    TF, TM = int(sys.argv[1]), int(sys.argv[2])
    import kshare_univ as U
    from kshare_probe import target
    for T in range(2, TM + 1):
        for fam in ("odd", "even"):
            for i in range(T):
                m = model(T, i, fam); c = sp.expand(closed(T, i, fam)); a = adm(T, i, fam)
                line = f"T = {T}, i = {i}, {fam}: admissible choices {a}; model == closed form {sp.expand(m - c) == 0}"
                if T <= TF:
                    Sx = U.setup(T, {0, T - 1}); mono, _ = target(T, {0, T - 1}, Sx, i, fam)
                    full = sp.expand(sp.sympify(str(U.symbolic(Sx, mono, U.Rows(Sx)))))
                    line += f"; model == full coefficient {sp.expand(m - full) == 0}"
                print(line, flush=True)
