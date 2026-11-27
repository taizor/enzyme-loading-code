"""Exact unsafe side: leading-face polynomial along the explicit families (forward and reversed)."""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert import MODULES
from gencert2 import terms_cached, patterns
from facepoly import face_poly, as_poly

UP = {1: ["A", "Ap"], 2: ["A", "Ap", "App"], 3: ["A0", "A1", "A2", "A3"]}
DN = {1: ["B", "Bp"], 2: ["B", "Bp", "Bpp"]}
NAME = {(1, 1): "sharedP1", (1, 2): "sharedPd", (2, 1): "sharedPd1", (2, 2): "sharedPdd", (3, 1): "sharedP31"}


def directions(nu, nd, kind, j=None):
    A, B = UP[nu], DN[nd]; K = A[nu]
    conv = MODULES[NAME[(nu, nd)]]
    sp = sorted({s for E, S, P in conv for s in (E, S, P, f"{E}:{S}")})
    wx = {s: -100 for s in sp}; wrate = {}
    if kind == "fwd":
        wx[f"P:{A[1]}"] = -27; wx[B[0]] = 100; wx[B[nd]] = 0; wx[f"P:{B[nd]}"] = 37
        wx["u_E1"] = 80; wx["u_P"] = -100; wx[f"u_{K}"] = -90
        sigma = tuple([1] * len(conv))
        for c, (E, S, P) in enumerate(conv):
            wrate[2 * c] = -100
            wrate[2 * c + 1] = 100 if (E == "P" and S == A[1] and P == A[0]) else -100
    else:   # reversed upstream (rev_family): upstream fluxes -1, downstream +1
        j = nu - 1 if j is None else j
        wx[A[0]] = 100; wx[f"{K}:{B[nd - 1]}"] = 50; wx[f"E1:{A[j]}"] = 0; wx[f"P:{B[nd]}"] = 0
        wx["u_E1"] = -100; wx["u_P"] = -100; wx[f"u_{K}"] = 50     # [K] = 2W*K:B -> u_K = W*K:B ~ e^{0.5 s}
        sigma = tuple(-1 if S in A and P in A else 1 for E, S, P in conv)
        for c, (E, S, P) in enumerate(conv):
            wrate[2 * c] = -100
            top_rel = (E == K and S == B[nd - 1] and P == B[nd]) or (E == "P" and S == B[nd] and P == B[nd - 1])
            wrate[2 * c + 1] = 100 if top_rel else -100
    return conv, sigma, wx, wrate


if __name__ == "__main__":
    nu, nd, kind = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    conv, sigma, wx, wrate = directions(nu, nd, kind)
    t0 = time.time(); terms, rank, species = terms_cached(conv, ())
    rays = dict(patterns(conv))[sigma]
    missing = [s for s in species if s not in wx and not any(s == E for E, _, _ in conv)]
    res = face_poly(conv, sigma, rays, terms, rank, species, wx, wrate)
    sg = -1 if int(rank) % 2 else 1
    print(f"(n_up, n_down) = ({nu}, {nd}), {kind}, sigma {sigma}, rank {rank} ({time.time()-t0:.0f}s)")
    for sc, d in res.items():
        print(f"   score {sc/100:+.2f}: stable-oriented face polynomial  {as_poly(d, sg)}")
