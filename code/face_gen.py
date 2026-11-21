"""Leading-face polynomials for general (n_up, n_down), family naming A0..An, B0..Bm (forward and reversed)."""
import os, sys, time
os.environ.setdefault("PYTHONHASHSEED", "0")
from gencert2 import terms_cached, patterns
from facepoly import face_poly, as_poly


def motif(nu, nd):
    A = [f"A{i}" for i in range(nu + 1)]; B = [f"B{i}" for i in range(nd + 1)]; K = A[nu]
    conv = [("E1", A[i], A[i + 1]) for i in range(nu)] + [("P", A[i + 1], A[i]) for i in range(nu)]
    conv += [(K, B[i], B[i + 1]) for i in range(nd)] + [("P", B[i + 1], B[i]) for i in range(nd)]
    return conv, A, B, K


def directions(nu, nd, kind):
    conv, A, B, K = motif(nu, nd)
    sp = sorted({s for E, S, P in conv for s in (E, S, P, f"{E}:{S}")} | {f"u_{E}" for E, _, _ in conv})
    wx = {s: -100 for s in sp}; wrate = {}
    if kind == "fwd":
        wx[f"P:{A[1]}"] = -27; wx[B[0]] = 100; wx[B[nd]] = 0; wx[f"P:{B[nd]}"] = 37
        wx["u_E1"] = 80; wx["u_P"] = -100; wx[f"u_{K}"] = -90
        sigma = tuple([1] * len(conv))
        for c, (E, S, P) in enumerate(conv):
            wrate[2 * c] = -100
            wrate[2 * c + 1] = 100 if (E == "P" and S == A[1] and P == A[0]) else -100
    else:
        j = nu - 1
        wx[A[0]] = 100; wx[f"{K}:{B[nd - 1]}"] = 50; wx[f"E1:{A[j]}"] = 0; wx[f"P:{B[nd]}"] = 0
        wx["u_E1"] = -100; wx["u_P"] = -100; wx[f"u_{K}"] = 50
        sigma = tuple(-1 if (S in A and P in A) else 1 for E, S, P in conv)
        for c, (E, S, P) in enumerate(conv):
            wrate[2 * c] = -100
            top = (E == K and S == B[nd - 1] and P == B[nd]) or (E == "P" and S == B[nd] and P == B[nd - 1])
            wrate[2 * c + 1] = 100 if top else -100
    return conv, sigma, wx, wrate


if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2]); kinds = sys.argv[3].split(",") if len(sys.argv) > 3 else ["fwd"]
    conv, A, B, K = motif(nu, nd)
    t0 = time.time(); terms, rank, species = terms_cached(conv, ())
    print(f"(n_up, n_down) = ({nu}, {nd}): {len(species)} species, {len(terms)} core terms, rank {rank} ({time.time()-t0:.0f}s)", flush=True)
    sg = -1 if int(rank) % 2 else 1
    for kind in kinds:
        conv, sigma, wx, wrate = directions(nu, nd, kind)
        t1 = time.time(); rays = dict(patterns(conv))[sigma]
        res = face_poly(conv, sigma, rays, terms, rank, species, wx, wrate)
        sc, d = next(iter(res.items()))
        a = nd * (nu + 2) - 1
        print(f"   {kind}: leading face (score {sc/100:+.2f})  {as_poly(d, sg)}   [a = {a}; c(W) = W^2 - {3*(nu-1)}W - {2*(2*nu-1)}]  ({time.time()-t1:.0f}s)", flush=True)
