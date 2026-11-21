"""Check of the parametrization of ksp_core_t1b.py at random sizes (lower word S1 on tiers j+1..L-2 with >= 3 tiers):
 the variables (N1, E, F, Mt) are >= 0, the full alternating word on j+1..L-1 has P = (m+1)P1 and components p_, q_ as in t1b, and the
 actual similarity of S1 (both phases) is one of USIMS (sign by the parity rule)."""
import sys, random
sys.argv = ["x", "1,1", "1"]
import ksp_core_dec as CD
def pr(seg):
    r = 1
    for v in seg: r *= v + 1
    return r
random.seed(5); bad = 0; cnt = 0
for _ in range(4000):
    T = random.randint(7, 11); L = T - 1; j = random.randint(1, L - 5); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
    seg = ns[j + 1:L]; S1 = seg[:-1]; m = seg[-1]; n1 = S1[0]; PP1 = pr(S1[1:]); P1 = (n1 + 1) * PP1
    G1, a1, b1 = CD.alt(S1, 0); comps = [abs(a1), abs(b1)]; p1 = [c for c in comps if n1 * PP1 <= c < n1 * PP1 + PP1 // 2]
    if len(p1) != 1: bad += 1; print("p1", S1, comps); continue
    p1 = p1[0]; e1 = p1 - n1 * PP1; E = e1 - 1; F = PP1 - 4 - 2 * E
    if E < 0 or F < 0: bad += 1; print("EF", S1, E, F); continue
    q1 = P1 - 1 - p1; k = L - 1 - j; kodd = k % 2 == 1
    p_ = (m + 1) * p1 + (m if kodd else 0); P = (m + 1) * P1
    Gf, af, bf = CD.alt(seg, 0); compsf = sorted([abs(af), abs(bf)])
    if sorted([p_, P - 1 - p_]) != compsf or abs(Gf) != P: bad += 1; print("full", seg, compsf, p_); continue
    sg = 1 if (j % 2 == 1) == (T % 2 == 1) else -1
    US = [(-sg * P1, -sg * p1, sg * q1), (-sg * P1, sg * q1, -sg * p1)]
    for first in (0, 1):
        s = CD.alt(S1, first); cnt += 1
        if tuple(int(v) for v in s) not in US: bad += 1; print("sim", S1, first, s, US)
print(f"{cnt} similarity checks at random sizes; failures {bad}")
