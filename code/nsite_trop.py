"""Leading term of (-1)^r e_r prod x for the n-site cycle along a monomial curve (tropdet), all conversions forward."""
import sys, sympy as sp_
from tropdet import lead_term
def nconv(n): return [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
def lead(n, wx, wrate, sigma=None):
    conv = nconv(n); sigma = sigma or tuple([1] * len(conv))
    D, top, detLP, r = lead_term(conv, sigma, wx, wrate)
    return sp_.factor((-1) ** r * D / detLP), top
def guess3():
    wx = {f"S{i}": -3 for i in range(4)}
    for i in range(3): wx[f"E:S{i}"] = -3; wx[f"F:S{i+1}"] = -3
    wx["E:S0"] = -1; wx["F:S3"] = 1; wx["u_F"] = 3; wx["u_E"] = -3
    wr = {0: 2, 1: -4, 2: 2, 3: -4, 4: 2, 5: -4, 6: -4, 7: 2, 8: 2, 9: -4, 10: 2, 11: -4}
    return wx, wr
if __name__ == "__main__":
    wx, wr = guess3(); print("3-site guess:", lead(3, wx, wr))
    wr[10] = -4; print("3-site guess b10 small:", lead(3, wx, wr))
