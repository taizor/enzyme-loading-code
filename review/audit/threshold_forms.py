"""v2.29 THRESHOLD-FORMULA-AUDIT: the forms of Theorem 25 as printed in the main text (journal/main.md, section 6.2)
against lib/h1.Path.forms() and lib/domains.rule on explicit paths (exact integers).

v2.31 (external audit, Priority D): fail-closed. Exit 0 only if all N paths were compared (N = 3000 unless --paths), every
path compared every form (T - 1 tier forms and the last forms), and there was no mismatch; otherwise exit 1. Every mismatch
is written with the path, the form, the expected value (lib) and the printed value (text). An empty comparison is a failure.
This is a regression check of the printed formulas against the implementation, not a proof for every length.
  python3 threshold_forms.py [--paths N] [--damage delta|beta|drop|empty|short]   (damages are negative tests)"""
import sys, random, math
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lib'))
import h1, domains
rng = random.Random(2029)
DAMAGE = sys.argv[sys.argv.index('--damage') + 1] if '--damage' in sys.argv else None
NPATHS = int(sys.argv[sys.argv.index('--paths') + 1]) if '--paths' in sys.argv else 3000


def text_forms(ns):
    T = len(ns); L = T - 1
    pr = lambda a, b: math.prod(ns[u] + 1 for u in range(a, b + 1))
    P = lambda k: pr(k, L); Pi = lambda i: pr(0, i - 1); M = lambda i: pr(i + 1, L - 1)
    out = {}
    d = [0]
    for i in range(L + 1): d.append((ns[i] + 1) * d[i] + (-1) ** i)
    for i in range(L):
        c = Pi(i) - d[i]
        b = ns[i] * (c * M(i) * (ns[L] + 2) + 2 * d[i] * P(i + 1)) + sum(ns[j] * (P(j + 1) if (j - (L - 1)) % 2 == 0 else M(j)) for j in range(i + 1, L))
        if DAMAGE == 'beta' and i == 0:
            b += 1                                   # damage: a wrong linear coefficient of the first form
        out[i] = (b, (2 * ns[i] * Pi(i) + 1) * M(i) - (0 if DAMAGE == 'delta' else 1))   # damage delta: the rule without - 1
    if T % 2 == 1:
        e = sum(ns[j] * pr(j + 1, L - 1) for j in range(1, L) if j % 2 == 1)
        g = sum(ns[j] * pr(j + 1, L - 2) for j in range(0, L - 1) if j % 2 == 0)
        out['L'] = (ns[0] * P(1) + ns[L] * (2 * e + 1) + sum(ns[j] * P(j + 1) for j in range(2, L - 1) if j % 2 == 0), (ns[L - 1] + 1) * g)
    else:
        h = ns[L] * (ns[L - 1] + 1) + 1
        G = sum(ns[j] * pr(j + 1, L - 2) for j in range(0, L - 2) if j % 2 == 0)
        e1 = sum(ns[j] * pr(j + 1, L - 1) for j in range(1, L - 1) if j % 2 == 1)
        g1 = sum(ns[j] * pr(j + 1, L - 3) for j in range(0, L - 2) if j % 2 == 0)
        f1 = 1 + sum(ns[j] * pr(j + 1, L - 3) for j in range(1, L - 3) if j % 2 == 1)
        out['L'] = (G * h + ns[L] * (2 * e1 + ns[L - 1] + 2), (ns[L - 2] + 1) * ((2 * ns[L] + 1) * g1 + 2 * ns[L] * f1))
        e2 = ns[1] * pr(2, L - 1) + sum(ns[j] * pr(j + 1, L - 1) for j in range(2, L) if j % 2 == 0)
        out['L+1'] = (ns[0] * ns[1] * P(2) + ns[L] * (2 * e2 + 1) + sum(ns[j] * P(j + 1) for j in range(3, L - 1) if j % 2 == 1),
                      (ns[L - 1] + 1) * (ns[0] * ns[1] * pr(2, L - 2) + sum(ns[j] * pr(j + 1, L - 2) for j in range(3, L - 1) if j % 2 == 1)))
    if DAMAGE == 'drop':
        out.pop('L', None)                           # damage: a last form missing from the printed set
    return out


bad = 0; n = 0; nforms = 0
mism = []
runs = 0 if DAMAGE == 'empty' else (NPATHS - 1 if DAMAGE == 'short' else NPATHS)
for _ in range(runs):
    T = rng.randint(3, 12); ns = [rng.randint(1, 6) for _ in range(T)]
    tf = text_forms(ns)
    hf = h1.Path([('t', x - 1) for x in ns]).forms()
    rl = domains.rule(ns)
    ref = {i: tuple(rl[i]) for i in range(len(ns) - 1)}
    for k, v in hf.items(): ref[k] = tuple(v)
    n += 1
    exp_keys = set(range(T - 1)) | ({'L'} if T % 2 == 1 else {'L', 'L+1'})
    if set(ref) != exp_keys:
        mism.append((ns, 'lib', 'forms ' + str(sorted(map(str, exp_keys))), 'lib gives ' + str(sorted(map(str, ref)))))
    for k in sorted(set(tf) | set(ref), key=str):
        nforms += 1
        if k not in tf or k not in ref or tuple(map(int, tf[k])) != tuple(map(int, ref[k])):
            mism.append((ns, k, ref.get(k), tf.get(k)))
bad = len(mism)
for ns, k, e, a in mism[:20]:
    print(f'MISMATCH path {ns} form {k}: expected (lib) {e}, printed (text) {a}')
print(f'{n} paths, {nforms} forms compared, {bad} mismatches')
ok = n == NPATHS and n > 0 and nforms > 0 and bad == 0
if n != NPATHS:
    print(f'FAIL: {n} paths compared, {NPATHS} expected')
print('THRESHOLD-FORMS:', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
