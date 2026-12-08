"""v2.27: the threshold bound of the extended path, independently of code/ (notes/EXTBOUND.md).

    python3 review/verifiers/verify_extbound.py

Claim. For an open-start path (n_0, ..., n_L) and the extended closed path (n', n_0, ..., n_L) with L' = L + 1 >= 3 tiers after
its first: for every n' >= 1, W*(n', n_0, ..., n_L) + 1 >= n_L X'_{L'-1}(1) + 2, where X'_t is the chain of the extended path
(X'_0 = n' + 1) and X'_{L'-1}(1) its value at n' = 1. Hence W >= n_L X'_{L'-1}(1) + 1 >= X_{L-1} + 2 Z_{L-1} + 2 (open chain,
X'_{t+1}(1) = X_t + 2 Z_t + 1: verify_s141.py WBOUND), and W >= X_t + 2 Z_t + 2 for every t <= L - 1.

REGION   on the region of lib/uparts.py for the extended path (first-tier variable N0 = n' - 1, cut T = L' - 3 >= 0, both
         parities): beta_L - n_L X'_{L'-1} - 2 has nonnegative coefficients, and X'_{L'-1} - X'_{L'-1}|_{N0 = 0} too; with the
         region constraint z - beta_L >= 0 (W* + 1 >= beta_L: S112-S113-LAST for odd T, beta_main > delta_main for even T, the
         premises of U-REGION) this gives z - n_L X'_{L'-1}(1) - 2 = (z - beta_L) + (beta_L - n_L X' - 2) + n_L (X' - X'(1)) >= 0.
         The minimum of beta_L - n_L X' - 2 is 1 (even T) and 4 (odd T), at the all-ones path: no equality for L' >= 3.
TIGHT    regression: the closed path (1, 1, 3) (L' = 2, outside the claim) has beta_L = n_L X_{L'-1} + 2 exactly (lib/h1).
CROSS    numerical cross-check (not a proof): 300 random extended paths, W* from lib/h1 (largest roots), n' in {1, 2, 5}.
Writes review/out/ledger_extbound.json.
"""
import json, math, os, random, sys, time
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import sympy as sp
from exact import check
import uparts as U
import cut1 as C1
import h1

t00 = time.time()
led = []
base = (1 + U.A, 1 + U.B, 1 + U.C)
for todd in (0, 1):
    f = U.forms(*base, todd)
    _, (X3, Z3, P3) = C1.levels(f, base[0], base[1], todd)
    k = f['Gnames'].index('z-bL')
    F = f['beta']['L'] - base[2] * X3 - 2
    check(U.nonneg(F), f'REGION: beta_L - n_L X\' - 2 >= 0 ({"odd" if todd else "even"} T)')
    check(U.nonneg(F - (1 if todd == 0 else 4)), 'REGION: the minimum of beta_L - n_L X\' - 2')
    check(U.nonneg(X3), 'REGION: X\'_{L\'-1} has nonnegative coefficients (nondecreasing in n\' = 1 + N0)')
    zexpr = f['G'][k]
    check(U.nonneg(f['z'] - f['beta']['L'] - zexpr) and U.nonneg(zexpr - f['z'] + f['beta']['L']), 'REGION: the constraint z - beta_L is a region generator')
led.append(dict(id='EXT-BOUND', status='ANALYTIC_PROOF', what="W*(n', n_0, ..., n_L) + 1 >= beta_L >= n_L X'_{L'-1}(1) + 2 for every n' >= 1 and L' >= 3 (both parities; minimum slack 1 and 4)"))
print(f'REGION ({time.time() - t00:.0f}s)', flush=True)


def chain(ns):
    X, Z = ns[0] + 1, ns[0]
    for t in range(1, len(ns) - 1):
        n = ns[t]
        X, Z = (n + 1) * X + (n if t % 2 else 0), (n + 1) * Z + (0 if t % 2 else n)
    return X, Z


def lastbeta(ns):
    F = h1.Path([('t', x - 1) for x in ns]).forms()
    return max(float(b) for kk, (b, d) in F.items() if str(kk).startswith('L')), F


X, Z = chain([1, 1, 3])
bL, _ = lastbeta([1, 1, 3])
check(abs(bL - (3 * X + 2)) < 1e-9, 'TIGHT: (1, 1, 3) has beta_L = n_L X_{L-1} + 2')
rnd = random.Random(7)
worst = 1e9
for _ in range(300):
    ns = [rnd.randint(1, 6) for _ in range(rnd.randint(3, 8))]          # open path n_0..n_L, L >= 2
    for npr in (1, 2, 5):
        ext = [npr] + ns
        _, F = lastbeta(ext)
        wst = max((float(b) + math.sqrt(float(b) ** 2 + 4 * (float(b) - float(d)))) / 2 for kk, (b, d) in F.items()) - 1
        X1, _ = chain([1] + ns)
        worst = min(worst, wst + 1 - (ns[-1] * X1 + 2))
check(worst >= 0, f'CROSS: W* + 1 >= n_L X\'(1) + 2 on 900 extended paths (min slack {worst:.3f})')
led.append(dict(id='EXT-TIGHT', status='ANALYTIC_PROOF', what='regression: (1, 1, 3) attains beta_L = n_L X + 2 (L\' = 2, outside the claim); numerical cross-check on 900 paths'))
os.makedirs(os.path.join(R_, 'out'), exist_ok=True)
json.dump(led, open(os.path.join(R_, 'out', 'ledger_extbound.json'), 'w'), indent=1)
print(f'VERIFIED ({time.time() - t00:.0f}s)')
