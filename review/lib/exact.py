"""Small exact helpers shared by the independent verifiers (and only by them: nothing here comes from code/).

Every check raises VerificationError (an explicit exception, so it is not removed by python -O), and importing
this module under python -O stops the run, so no verifier can silently skip a check.
"""
import sys

if sys.flags.optimize:
    sys.exit('the verifiers refuse to run under python -O')


class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def nonneg_coeffs(expr, gens):
    """True if expr, a polynomial in gens, has only nonnegative coefficients (exact; SymPy)."""
    import sympy as sp
    P = sp.Poly(sp.expand(expr), *gens)
    return all(c >= 0 for c in P.coeffs())


def exact_set_match(expected, found, what):
    """Expected and found are dicts key -> value; report missing, extra and differing keys."""
    miss = sorted(set(expected) - set(found), key=str)
    extra = sorted(set(found) - set(expected), key=str)
    check(not miss, f'{what}: {len(miss)} expected cases missing, e.g. {miss[:3]}')
    check(not extra, f'{what}: {len(extra)} unexpected cases, e.g. {extra[:3]}')
    diff = [k for k in expected if expected[k] != found[k]]
    check(not diff, f'{what}: {len(diff)} cases differ, e.g. {diff[:3]}')
