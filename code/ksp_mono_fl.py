"""ksp_mono_sym.py with python-flint (fast): sub-path monotonicity of the forms of Conjecture 64 for T = Tmin..Tmax,
as polynomials in a_t = n_t - 1 with nonnegative coefficients:  D_beta >= 0 and 2 D_beta - D_delta >= 0 for each
comparison (drop the last tier: form i -> form i; drop the first tier: form i -> form i + 1; clamped to the last form).
The closed forms are those of ksp_rule.py (rule_forms, last_odd, last_even), re-implemented over fmpz_mpoly.
Reports the comparisons by family.  Usage: ksp_mono_fl.py Tmin Tmax"""
import sys, flint
def forms(n, ctx):
    T = len(n); L = T - 1; one = ctx.from_dict({(0,) * ctx.nvars(): 1}); zero = one - one
    def prod(a, b):
        p = one
        for u in range(a, b + 1): p = p * (n[u] + 1)
        return p
    P = lambda k: prod(k, L); M = lambda i: prod(i + 1, L - 1)
    out = []; d = zero; Pi = one
    for i in range(L):
        c = Pi - d
        beta = n[i] * (c * M(i) * (n[L] + 2) + 2 * d * P(i + 1))
        for j in range(i + 1, L): beta += n[j] * (P(j + 1) if (j - (L - 1)) % 2 == 0 else M(j))
        delta = (2 * n[i] * Pi + 1) * M(i) - 1
        out.append(("rule", beta, delta))
        d = (n[i] + 1) * d + (1 if i % 2 == 0 else -1); Pi = Pi * (n[i] + 1)
    pr = prod
    if T % 2 == 1:
        e = zero; g = zero
        for j in range(1, L):
            if j % 2 == 1: e += n[j] * pr(j + 1, L - 1)
        for j in range(0, L - 1):
            if j % 2 == 0: g += n[j] * pr(j + 1, L - 2)
        beta = n[0] * pr(1, L) + n[L] * (2 * e + 1)
        for j in range(2, L - 1):
            if j % 2 == 0: beta += n[j] * pr(j + 1, L)
        out.append(("last_odd", beta, (n[L - 1] + 1) * g))
    else:
        h = n[L] * (n[L - 1] + 1) + 1; G = zero; ep = zero; gp = zero; fp = one; epp = n[1] * pr(2, L - 1); b2 = zero; d2 = n[0] * n[1] * pr(2, L - 2)
        for j in range(0, L - 2):
            if j % 2 == 0: G += n[j] * pr(j + 1, L - 2); gp += n[j] * pr(j + 1, L - 3)
        for j in range(1, L - 1):
            if j % 2 == 1: ep += n[j] * pr(j + 1, L - 1)
        for j in range(1, L - 3):
            if j % 2 == 1: fp += n[j] * pr(j + 1, L - 3)
        for j in range(2, L):
            if j % 2 == 0: epp += n[j] * pr(j + 1, L - 1)
        for j in range(3, L - 1):
            if j % 2 == 1: b2 += n[j] * pr(j + 1, L); d2 += n[j] * pr(j + 1, L - 2)
        out.append(("last_even", G * h + n[L] * (2 * ep + n[L - 1] + 2), (n[L - 2] + 1) * ((2 * n[L] + 1) * gp + 2 * n[L] * fp)))
        out.append(("extra_even", n[0] * n[1] * pr(2, L) + n[L] * (2 * epp + 1) + b2, (n[L - 1] + 1) * d2))
    return out
def nonneg(p): return p.is_zero() or all(v >= 0 for v in p.coeffs())
if __name__ == "__main__":
    import collections
    for T in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        ctx = flint.fmpz_mpoly_ctx.get(tuple(f"a{t}" for t in range(T)), "lex"); A = ctx.gens(); n = [1 + a for a in A]
        full = forms(n, ctx); res = collections.Counter(); bad = []
        for name, sub, shift in (("drop last", n[:-1], 0), ("drop first", n[1:], 1)):
            if len(sub) < 3: continue
            for i, (kind, bs, ds) in enumerate(forms(sub, ctx)):
                j = min(i + shift, len(full) - 1); kf, bf, df = full[j]
                Db = bf - bs; ok = nonneg(Db) and nonneg(2 * Db - (df - ds))
                res[(name, kind, kf)] += 1
                if not ok: bad.append((name, i, kind, kf))
        print(f"T = {T}: {sum(res.values())} comparisons, failures {len(bad)} {bad[:3]}; families {dict(res)}", flush=True)
