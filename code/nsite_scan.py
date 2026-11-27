import sys, itertools, sympy as sp_
from nsite_trop import lead
W = sp_.Symbol("W")
def gen(n, phos_bits, kin_bits=None):
    wx = {f"S{i}": -3 for i in range(n + 1)}
    for i in range(n): wx[f"E:S{i}"] = -3; wx[f"F:S{i+1}"] = -3
    wx["E:S0"] = -1; wx[f"F:S{n}"] = 1; wx["u_F"] = 3; wx["u_E"] = -3
    wr = {}
    for i in range(n):
        kb = kin_bits[i] if kin_bits else (1, 0)
        wr[2 * i] = 2 if kb[0] else -4; wr[2 * i + 1] = 2 if kb[1] else -4
    for i in range(n):
        c = n + i; wr[2 * c] = 2 if phos_bits[2 * i] else -4; wr[2 * c + 1] = 2 if phos_bits[2 * i + 1] else -4
    return wx, wr
def root(D):
    if D == 0: return None
    num = sp_.numer(sp_.together(D)); P = sp_.Poly(num, W)
    rr = [float(r) for r in P.real_roots() if r > 0]
    return max(rr) if rr else 0.0
def _main():
  pass
if __name__ == "__main__":
 n = int(sys.argv[1]); best = {}
 for bits in itertools.product((0, 1), repeat=2 * n):
    D, top = lead(n, *gen(n, bits))
    r = root(D)
    if r is not None and r > 0.5:
        best[bits] = (r, D)
 for bits, (r, D) in sorted(best.items(), key=lambda t: -t[1][0])[:12]:
    print(bits, round(r, 4), D, flush=True)
