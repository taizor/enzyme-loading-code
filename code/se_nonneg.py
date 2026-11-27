"""Fast exact test 'all coefficients of a polynomial are >= 0' with symengine (expanded sum of terms, numeric coefficient
of each term).  Integer/rational coefficients only."""
import symengine as se
def term_coeff(tm):
    if tm.is_Number: return tm
    if tm.is_Mul:
        c = se.Integer(1)
        for a in tm.args:
            if a.is_Number: c *= a
        return c
    return se.Integer(1)          # a pure power/symbol
def nonneg_se(expr):
    e = se.expand(expr)
    terms = e.args if e.is_Add else (e,)
    return all(term_coeff(tm) >= 0 for tm in terms)
