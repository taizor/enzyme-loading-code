"""The second essential tail of the first family, II' = (L-1: C0+C1:10/01/00, L: C0+FC:10/01)  (ksp_decouple.py: the only
tail, with its mirror, that is not covered by a canonical tail plus the decoupled criterion).
 II' = S II + d;  in mirror coordinates s_U = -(b+1)(x'', -z''), x'' = x + e, z'' = z - e, e = b(c+1), s_f = (W+b+1) z''.
 save            writes ksp_tail_IIp.pkl (for ksp_p1g.py)
 bell N          Bellman of Lemma 85 with (x'', z''):  P''_tau = (W+b+1) z'' - (b+1) C_tau(x'', z'')  vs  Q_tau:
                 checks P''_tau >= Q_tau at W >= W_tau and threshold(II') <= max_{i<=L-2} W_i
 brute T k       brute-force threshold of II' (all carriers) vs the Bellman prediction
Usage: ksp_tailIIp.py save | bell N | brute T k"""
import sys, pickle, random, sympy as sp
from ksp_rule import all_forms
mode = sys.argv[1]
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(v) for v in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
def chain(ns, x, z):
    """C_tau: X on tier tau after the alternating carriers (Lemma 85), tau = 0..L-2; top sign +"""
    L = len(ns) - 1; be = [(ns[0] + 1) * x + ns[0] * z]
    for t in range(1, L - 1): be.append((ns[t] + 1) * be[-1] + ns[t] * (x if t % 2 else z))
    out = {}
    for tau in range(L - 1):
        v = ns[tau] * (x + z) if tau == 0 else ns[tau] * (be[tau - 1] + (x if tau % 2 else z))
        for t in range(tau + 1, L - 1): v = (ns[t] + 1) * v + ns[t] * (x if (L - t) % 2 else z)
        out[tau] = v
    return out
def Pp(ns, W):
    L = len(ns) - 1; b, c = ns[L - 1], ns[L]; e = b * (c + 1); x = (c + 1) * (W + 2) - 1 + e; z = W + 1 - e
    return {t: (W + b + 1) * z - (b + 1) * v for t, v in chain(ns, x, z).items()}
def Qc(ns, W):
    L = len(ns) - 1; b, c = ns[L - 1], ns[L]; x = (c + 1) * (W + 2) - 1; z = W + 1
    return {t: z * z - b * x - (b + 1) * v for t, v in chain(ns, x, z).items()}
def thr(ns, hi):
    lo = 0.0
    for _ in range(100):
        m = (lo + hi) / 2
        if m + 1 > ns[-2] * (ns[-1] + 1) and min(Pp(ns, m).values()) >= 0: hi = m
        else: lo = m
    return hi
if mode == "save":
    for rn, ln, k, r in pickle.load(open("ksp_alltails.pkl", "rb")):
        if rn == "C0+C1:10/01/00" and ln == "C0+FC:10/01": pickle.dump(r, open("ksp_tail_IIp.pkl", "wb")); print("saved")
elif mode == "bell":
    random.seed(9); bad = [0, 0, 0]; tot = 0; worst = 0
    for _ in range(int(sys.argv[2])):
        T = random.randint(4, 11); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 20, 50, 400]) for _ in range(T)]; r = roots(ns); F = all_forms([sp.Integer(v) for v in ns]); tot += 1
        for tau in range(L - 1):
            Wi = int(r[tau]) + 1; Q = (Wi + 1) ** 2 - F[tau][0] * (Wi + 2) + F[tau][1]
            if Qc(ns, Wi)[tau] != Q: bad[0] += 1
            for Wj in (Wi, 2 * Wi, 50 * Wi):
                if Pp(ns, Wj)[tau] < Qc(ns, Wj)[tau]: bad[1] += 1
        t = thr(ns, 4 * max(r)); worst = max(worst, t / max(r[:L - 1])); bad[2] += t > max(r[:L - 1]) * (1 + 1e-9)
    print(f"bell: {tot} sizes: Q_tau identity violations {bad[0]}, P''_tau < Q_tau at W >= W_tau: {bad[1]}, threshold above max W_i: {bad[2]}; max threshold / max_(i<=L-2) W_i = {worst:.6f}")
else:
    T, k = int(sys.argv[2]), int(sys.argv[3]); sys.argv = ["x", "IIp", str(T), "0"]; import ksp_p1g as P
    random.seed(4); ok = 0
    for _ in range(k):
        ns = [random.randint(1, 3) for _ in range(T)]; r = roots(ns); lo, hi = 0.5, 3 * max(r)
        for _ in range(50):
            m = (lo + hi) / 2
            if P.worst(ns, m, "all") >= -1e-10: hi = m
            else: lo = m
        pv = thr(ns, 4 * max(r)); good = abs(hi - pv) < 1e-6 * pv; ok += good
        print(f"II' T = {T}, n = {ns}: brute {hi:.5f}, Bellman {pv:.5f}, max_(i<=L-2) W_i = {max(r[:T - 2]):.5f}{'' if good else '  DIFF'}", flush=True)
    print(f"II' T = {T}: {ok}/{k} agree")
