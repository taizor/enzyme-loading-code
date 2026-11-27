"""(PART=E: the ENTERED part -- alive words ending in a pure f/e column -- with the entered-interval recursion.)
ALL-SIZES proof of the DEAD part of Conjecture 51 for fixed T (flint version of ks_dead_paths.py).
Backward paths of the Lemma 54 recursion; along a path the condition is  c * x0 + d <= W.  With D = prod_t (W - n_t + 1)^k_t
(the rho denominators), num = (W - c x0 - d) * D is a polynomial; it must be >= 0 for all W >= max_i K_i.
Certified by ONE form: linear K_j -> W = K_j + s, n_t = 1 + m_t, all coefficients >= 0; quadratic Q_j(W) = W^2 - b W - c
(largest root >= Kp_j - 1 = b since c >= 0) -> num = q Q_j + r1 W + r0 with q, r1 W + r0 >= 0 at W = Kp_j - 1 + s.
Usage: ks_dead_paths_flint.py T"""
import sys, os, time, random, collections, flint
from ks_rule import forms as forms_num
T = int(sys.argv[1]); L = T - 1
names = tuple(f"m{t}" for t in range(T))
C0 = flint.fmpz_mpoly_ctx.get(names + ("W",), "lex"); G0 = C0.gens(); Mv, Wv = G0[:T], G0[T]
C1 = flint.fmpz_mpoly_ctx.get(names + ("s",), "lex"); G1 = C1.gens(); M1, S1 = G1[:T], G1[T]
CM = flint.fmpz_mpoly_ctx.get(names, "lex"); GM = CM.gens()
N0 = [1 + m for m in Mv]; ONE = C0.from_dict({(0,) * (T + 1): 1})
def cands(t):
    """end -> list of (name, a_num, b_num, rho?, src); a = a_num / (W - n_t + 1) if rho else a_num (same for b)."""
    n = N0[t]; R = Wv + 1
    return {"h": [("G", n + 1, 0 * ONE, False, "l"), ("26", n, n + 1, False, "h"), ("17", R * n, R, True, "h")],
            "l": [("H", n + 1, n, False, "h"), ("P1", n * R, 0 * ONE, True, "l"), ("8", R, R * n, True, "h")],
            "dh": [("Gd", n + 1, 0 * ONE, False, "dl"), ("Q1", n * R, 0 * ONE, True, "h"), ("K3", n, 0 * ONE, False, "l"), ("K6", n, n, False, "h")],
            "dl": [("Hd", n + 1, n, False, "dh"), ("P1", n * R, 0 * ONE, True, "l"), ("K4", n, n, False, "h"), ("8d", R, R * n, True, "dh")],
            "eh": [("GE", n + 1, 0 * ONE, False, "el"), ("17", R * n, R, True, "h"), ("23", n, 1 + 0 * ONE, False, "l"), ("26", n, n + 1, False, "h")],
            "el": [("HE", n + 1, n, False, "eh"), ("P17", n * R, -R, True, "l"), ("24", n, n - 1, False, "h"), ("8E", R, R * n, True, "eh")]}
CANDS = {t: cands(t) for t in range(1, L)}
if os.environ.get("REDUCED"):   # Lemma 57: rho letters 17, 8, Q1, 8d, 8E are dominated by 26, H, K6, Hd, HE
    DROP = {"17", "8", "Q1", "8d", "8E"}
    CANDS = {t: {e: [c for c in v if c[0] not in DROP] for e, v in d.items()} for t, d in CANDS.items()}
START = {"h": [(N0[0] + 1, False)], "l": [(N0[0] * (Wv + 1), True)], "dh": [(N0[0], False)], "dl": [(N0[0] * (Wv + 1), True)],
         "eh": [(N0[0] + 1, False)], "el": [((N0[0] - 1) * (Wv + 1), True), (1 * ONE, False)]}   # el0 = max((n0-1) rho0, 1)
def den_t(t): return Wv - N0[t] + 1
# ---- forms in C_M (polynomials in m) ----
def forms_poly():
    P = lambda k: _prod([GM[q] + 2 for q in range(k, T)]); B = {-1: 0 * GM[0]}
    for t in range(T): B[t] = (GM[t] + 2) * B[t - 1] + (2 if t % 2 else 1) * (GM[t] + 1) if t > 0 else GM[0] + 1
    out = []
    for i in range(T):
        n = GM[i] + 1; A = sum([(GM[j] + 1) * P(j + 1) for j in range(i + 1, T) if (j - (L - 1)) % 2 == 0], 0 * GM[0])
        if T % 2 == 1: out.append(("lin", n * (B[i - 1] + 1 + i % 2) * P(i + 1) + A - 1))
        elif i % 2 == 1: out.append(("lin", n * (B[i - 1] + 2) * P(i + 1) + A - 1))
        else:
            Kp = n * ((B[i - 1] + 1) * P(i + 1) + 1) + A - 1; out.append(("quad", Kp - 1, Kp - n * A))   # Q = W^2 - b W - c
    return out
def _prod(xs):
    r = 1 + 0 * GM[0]
    for x in xs: r = r * x
    return r
FORMS = forms_poly()
import os
if os.environ.get('SANITY'):   # lower every form by 1: the certificate must then FAIL somewhere
    FORMS = [(F[0], F[1] - 1) if F[0] == 'lin' else (F[0], F[1] - 1, F[2] - 1) for F in FORMS]
def to_C1(pm):          # polynomial in m (C_M) -> C1
    return pm.compose(*M1, ctx=C1)
def nonneg(p): return all(int(c) >= 0 for c in p.coeffs())
def in_W(p):
    """C0 polynomial -> dict W-degree -> C_M polynomial"""
    out = collections.defaultdict(lambda: 0 * GM[0])
    for mon, c in p.to_dict().items():
        k = mon[T]; out[k] = out[k] + CM.from_dict({mon[:T]: c})
    return out
def certify(num, order):
    for j in order:
        F = FORMS[j]
        if F[0] == "lin":
            q = num.compose(*M1, to_C1(F[1]) + S1, ctx=C1)
            if nonneg(q): return ("lin", j)
    for j in order:
        F = FORMS[j]
        if F[0] != "quad": continue
        b, c = F[1], F[2]
        if not nonneg(to_C1(c)): continue
        co = in_W(num); deg = max(co) if co else 0; q = {}
        for k in range(deg, 1, -1):
            ck = co.get(k, 0 * GM[0])
            if ck == 0: continue
            q[k - 2] = ck; co[k - 1] = co.get(k - 1, 0 * GM[0]) + ck * b; co[k - 2] = co.get(k - 2, 0 * GM[0]) + ck * c; co[k] = 0 * GM[0]
        Wsub = to_C1(b) + S1
        qpoly = sum([to_C1(v) * Wsub ** k for k, v in q.items()], 0 * S1)
        rpoly = to_C1(co.get(1, 0 * GM[0])) * Wsub + to_C1(co.get(0, 0 * GM[0]))
        if nonneg(qpoly) and nonneg(rpoly): return ("quad", j)
    return None

# ---- CRUDE mode for high-degree paths: replace rho_t by a W-free upper bound rho_hat_t (valid for W >= max K):
#   t in 1..L-1: W >= K_t >= 2 n_t (n_{t+1}+1) - 1  ->  rho_t <= 2 (n_{t+1}+1) / (2 n_{t+1} + 1)
#   t = 0:       W >= K_1 >= 2 n_0 + 2 n_1 - 1       ->  rho_0 <= (2 n_0 + 2 n_1) / (n_0 + 2 n_1)
# Every step map is increasing in its rho (a, b >= 0, and P17 = rho (n l - 1) with n l >= 1), so the path value only grows.
def rho_hat(t):
    if t == 0: return (2 * N0[0] + 2 * N0[1], N0[0] + 2 * N0[1])
    return (2 * (N0[t + 1] + 1), 2 * N0[t + 1] + 1)
def crude_num(lab, end):
    """rebuild the path with rho_t -> rho_hat_t; returns num (linear in W) with positive denominator cleared"""
    steps = [(int(x.split(":")[0]), x.split(":")[1]) for x in lab[1:]]
    fin = lab[0]; nL = N0[L]
    c, d = {"L7": (nL + 1, -1 * ONE), "L4": (nL * ONE, nL - 1), "L3": (nL * ONE, -1 * ONE)}[fin]
    den = 1 * ONE
    for (t, nm) in steps:
        n = N0[t]; rn, rd = rho_hat(t)
        A = {"G": (n + 1, 0, 0), "26": (n, n + 1, 0), "17": (n, 1, 1), "H": (n + 1, n, 0), "P1": (n, 0, 1), "8": (1, n, 1),
             "Gd": (n + 1, 0, 0), "Q1": (n, 0, 1), "K3": (n, 0, 0), "K6": (n, n, 0), "Hd": (n + 1, n, 0), "K4": (n, n, 0), "8d": (1, n, 1),
             "GE": (n + 1, 0, 0), "23": (n, 1, 0), "HE": (n + 1, n, 0), "P17": (n, -1, 1), "24": (n, n - 1, 0), "8E": (1, n, 1)}[nm]
        a, b, isr = A
        if isr:   # a, b multiplied by rho_hat = rn / rd
            c, d, den = c * a * rn, c * b * rn + d * rd, den * rd
        else:
            c, d = c * a, c * b + d
    x0s = {"h": [(N0[0] + 1, 0)], "l": [(N0[0], 1)], "dh": [(N0[0] * ONE, 0)], "dl": [(N0[0], 1)], "eh": [(N0[0] + 1, 0)], "el": [(N0[0] - 1, 1), (1 * ONE, 0)]}[end]
    out = []
    rn, rd = rho_hat(0)
    for x, isr in x0s:
        if isr: out.append(Wv * den * rd - c * x * rn - d * rd)
        else: out.append(Wv * den - c * x - d)
    return out

# ---- PERTURBATIVE mode for high-degree paths: rho_t = 1 + e_t with 0 <= e_t <= 2 n_t / W (W >= 2 n_t - 2).
# LHS(path) = V0 + sum_{S nonempty} coef_S e^S  <=  V0 + E / W,  E = sum over POSITIVE coef_S of coef_S prod (2 n_t)^{k_t}
# (negative terms dropped, W >= 1).  Then W >= K_j with K_j - V0 >= 0 and K_j (K_j - V0) - E >= 0 (coefficients in m)
# gives W (W - V0) >= K_j (K_j - V0) >= E.  For a quadratic form use its lower bound b_j = Kp_j - 1.
CE = flint.fmpz_mpoly_ctx.get(names + tuple(f"e{t}" for t in range(T)), "lex"); GE = CE.gens(); ME, EE = GE[:T], GE[T:]
NE = [1 + x for x in ME]
def pert_lhs(lab, end):
    steps = [(int(x.split(":")[0]), x.split(":")[1]) for x in lab[1:]]
    nL = NE[L]; one = 1 + 0 * ME[0]
    c, d = {"L7": (nL + 1, -1 * one), "L4": (nL * one, nL - 1), "L3": (nL * one, -1 * one)}[lab[0]]
    for (t, nm) in steps:
        n = NE[t]; r = 1 + EE[t]
        a, b = {"G": (n + 1, 0), "26": (n, n + 1), "17": (r * n, r), "H": (n + 1, n), "P1": (n * r, 0), "8": (r, r * n),
                "Gd": (n + 1, 0), "Q1": (n * r, 0), "K3": (n, 0), "K6": (n, n), "Hd": (n + 1, n), "K4": (n, n), "8d": (r, r * n),
                "GE": (n + 1, 0), "23": (n, 1), "HE": (n + 1, n), "P17": (n * r, -r), "24": (n, n - 1), "8E": (r, r * n)}[nm]
        c, d = c * a, c * b + d
    r0 = 1 + EE[0]
    x0s = {"h": [NE[0] + 1], "l": [NE[0] * r0], "dh": [NE[0] * one], "dl": [NE[0] * r0], "eh": [NE[0] + 1], "el": [(NE[0] - 1) * r0, one]}[end]
    return [c * x + d for x in x0s]
def pert_certify(lhs, order):
    V0 = 0 * GM[0]; E = 0 * GM[0]
    for mon, co in lhs.to_dict().items():
        mm, ee = mon[:T], mon[T:]
        term = CM.from_dict({mm: co})
        if sum(ee) == 0: V0 = V0 + term
        elif co > 0:
            f = term
            for t, k in enumerate(ee):
                for _ in range(k): f = f * (2 * (GM[t] + 1))
            E = E + f
    for j in order:
        F = FORMS[j]; Kj = F[1] if F[0] == "lin" else F[1]      # quadratic: lower bound b = Kp - 1
        g1 = Kj - V0
        if all(int(x) >= 0 for x in g1.coeffs()) and all(int(x) >= 0 for x in (Kj * g1 - E).coeffs()): return ("pert", j)
    return None

# ---- RHO-TILDE mode: W + 1 >= n_t prod_{u != t}(n_u + 1) (every K_i >= n_i prod_{u != i}(n_u+1) - 1 since B_{i-1}+1 >=
# prod_{u<i}(n_u+1)), so e_t = rho_t - 1 = n_t/(W - n_t + 1) <= 1/(prod_{u != t}(n_u+1) - 1) <= 2/prod_{u in S}(n_u+1) for any
# S inside {u != t} (prod >= 2).  rho_t -> 1 + 2/prod_S: the path value becomes W-free; certify K_j * Den - Num >= 0.
def rt_num(lab, end, radius):
    steps = [(int(x.split(":")[0]), x.split(":")[1]) for x in lab[1:]]
    nL = N0[L]
    c, d = {"L7": (nL + 1, -1 * ONE), "L4": (nL * ONE, nL - 1), "L3": (nL * ONE, -1 * ONE)}[lab[0]]
    den = 1 * ONE
    def rt(t):
        S = [u for u in range(T) if u != t and abs(u - t) <= radius]
        pr = _prod1([N0[u] + 1 for u in S]); return (pr + 2, pr)      # rho <= (pr + 2)/pr
    for (t, nm) in steps:
        n = N0[t]
        a, b, isr = {"G": (n + 1, 0, 0), "26": (n, n + 1, 0), "17": (n, 1, 1), "H": (n + 1, n, 0), "P1": (n, 0, 1), "8": (1, n, 1),
             "Gd": (n + 1, 0, 0), "Q1": (n, 0, 1), "K3": (n, 0, 0), "K6": (n, n, 0), "Hd": (n + 1, n, 0), "K4": (n, n, 0), "8d": (1, n, 1),
             "GE": (n + 1, 0, 0), "23": (n, 1, 0), "HE": (n + 1, n, 0), "P17": (n, -1, 1), "24": (n, n - 1, 0), "8E": (1, n, 1)}[nm]
        if isr:
            rn, rd = rt(t); c, d, den = c * a * rn, c * b * rn + d * rd, den * rd
        else: c, d = c * a, c * b + d
    rn, rd = rt(0)
    x0s = {"h": [(N0[0] + 1, 0)], "l": [(N0[0], 1)], "dh": [(N0[0] * ONE, 0)], "dl": [(N0[0], 1)], "eh": [(N0[0] + 1, 0)], "el": [(N0[0] - 1, 1), (1 * ONE, 0)]}[end]
    out = []
    for x, isr in x0s:
        if isr: out.append(Wv * den * rd - c * x * rn - d * rd)
        else: out.append(Wv * den - c * x - d)
    return out
def _prod1(xs):
    r = 1 * ONE
    for x in xs: r = r * x
    return r
random.seed(1); SAMPLES = [[1] * T] + [[random.randint(1, 6) for _ in range(T)] for _ in range(10)]
def numeric_rank(path, end):
    score = [0] * T
    for ns in SAMPLES:
        Kv = forms_num(ns)
        def E(w):
            rho = lambda t: (w + 1) / (w - ns[t] + 1); c, d = {"L7": (ns[L] + 1, -1), "L4": (ns[L], ns[L] - 1), "L3": (ns[L], -1)}[path[0]]
            for (t, nm) in path[1:]:
                n = ns[t]; r = rho(t)
                a, b = {"G": (n + 1, 0), "26": (n, n + 1), "17": (r * n, r), "H": (n + 1, n), "P1": (n * r, 0), "8": (r, r * n),
                        "Gd": (n + 1, 0), "Q1": (n * r, 0), "K3": (n, 0), "K6": (n, n), "Hd": (n + 1, n), "K4": (n, n), "8d": (r, r * n),
                        "GE": (n + 1, 0), "23": (n, 1), "HE": (n + 1, n), "P17": (n * r, -r), "24": (n, n - 1), "8E": (r, r * n)}[nm]
                c, d = c * a, c * b + d
            x0 = {"h": ns[0] + 1, "l": ns[0] * rho(0), "dh": ns[0], "dl": ns[0] * rho(0), "eh": ns[0] + 1, "el": max(1, (ns[0] - 1) * rho(0))}[end]
            return w - c * x0 - d
        a, b = 2.0 * max(ns), max(Kv)
        for _ in range(60):
            mid = (a + b) / 2
            if E(mid) >= 0: b = mid
            else: a = mid
        for j in range(T): score[j] += Kv[j] >= b * (1 - 1e-9)
    return sorted(range(T), key=lambda j: -score[j])
t0 = time.time()
PART = os.environ.get("PART", "dead")
if PART == "dead": stack = [(L - 1, "dl", (N0[L] + 1) * ONE, -1 * ONE, [0] * T, ("L7",)), (L - 1, "dh", N0[L] * ONE, (N0[L] - 1) * ONE, [0] * T, ("L4",))]
else: stack = [(L - 1, "el", N0[L] * ONE, -1 * ONE, [0] * T, ("L3",)), (L - 1, "eh", N0[L] * ONE, (N0[L] - 1) * ONE, [0] * T, ("L4",))]
res_all = []; n_open = 0; SKIPPED = []
while stack:
    t, end, cN, dN, k, lab = stack.pop()
    if t == 0:
      for x0, r0 in START[end]:
          if r0:  # x0 = x0_num / (W - n0 + 1)
              k2 = list(k); k2[0] += 1; Dp = _ = None
              cX, dX = cN * x0, dN * den_t(0)
          else: k2 = k; cX, dX = cN * x0, dN
          Dpoly = 1 * ONE
          for tt in range(T):
              for _ in range(k2[tt]): Dpoly = Dpoly * den_t(tt)
          num = Wv * Dpoly - cX - dX
          path = (lab[0],) + tuple((int(x.split(":")[0]), x.split(":")[1]) for x in lab[1:])
          order = numeric_rank(path, end); _t = time.time()
          if os.environ.get("VERBOSE"): print("   >", " ".join(lab), end, flush=True)
          degW = max((mon[T] for mon in num.to_dict()), default=0)
          if degW > int(os.environ.get("MAXDEG", "99")):
              if os.environ.get("VERBOSE"): print("     pert", flush=True)
              ok = all(pert_certify(lh, order) for lh in pert_lhs(lab, end))
              if ok: res_all.append(("pert",)); continue
              ok = False
              for rad in tuple(int(x) for x in os.environ.get('RADII', '1,2,3,99').split(',')):
                  if os.environ.get("VERBOSE"): print("     rtilde", rad, flush=True)
                  if all(certify(cn, order) for cn in rt_num(lab, end, rad)): ok = True; break
              if ok: res_all.append(("rtilde", rad)); continue
              SKIPPED.append((lab, end, degW)); res_all.append("skip"); n_open += 1; print("  OPEN(crude)", " ".join(lab), "start:" + end, flush=True); continue
          res = certify(num, order)
          if time.time() - _t > 5: print(f"  slow {time.time() - _t:.0f}s degW={degW}", " ".join(lab), flush=True)
          res_all.append(res)
          if res is None: n_open += 1; print("  OPEN", " ".join(lab), "start:" + end, flush=True)

      continue
    for nm, a, b, isr, src in CANDS[t][end]:
        if isr:
            k2 = list(k); k2[t] += 1
            stack.append((t - 1, src, cN * a, cN * b + dN * den_t(t), k2, lab + (f"{t}:{nm}",)))
        else:
            stack.append((t - 1, src, cN * a, cN * b + dN, k, lab + (f"{t}:{nm}",)))
print("skipped (degW > MAXDEG):", len(SKIPPED), collections.Counter(d for _, _, d in SKIPPED))
print(f"T = {T}: {len(res_all)} paths, open {n_open}  ({time.time() - t0:.0f} s); forms used:", collections.Counter(r for r in res_all if r and r != 'skip'), flush=True)
