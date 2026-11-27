"""Reversed-upstream mechanism as a 2x2 sensitivity matrix.
Network: n-site upstream cycle A0..An (E1, P), K = An phosphorylates B0 -> B1, P dephosphorylates B1.
Upstream rungs reversed, downstream forward.  Tangent equations in z = d log x (per conversion, mu per rung):
   binding  E + S <-> C :  eq: z_C = z_E + z_S ;  irr fwd: z_E + z_S = mu ;  irr rev: z_C = mu
   catalysis C <-> Q + E:  eq: z_C = z_E + z_Q ;  irr fwd: z_C = mu        ;  irr rev: z_E + z_Q = mu
Chart: z_A0 = z_{K:B0} = 0 and (z_E1, z_P) free.  s = d(z_{E1:Aj}, z_{P:B1}) / d(z_E1, z_P).
Critical coefficient = det(W I + s) = W^2 + tr(s) W + det(s).  Search all irr/eq patterns for the largest root."""
import sys, itertools, numpy as np


ND = 1


def build(n):
    nd = ND
    conv = [("E1", f"A{i}", f"A{i+1}") for i in range(n)] + [("P", f"A{i+1}", f"A{i}") for i in range(n)]
    conv += [(f"A{n}", f"B{q}", f"B{q+1}") for q in range(nd)] + [("P", f"B{q+1}", f"B{q}") for q in range(nd)]
    rung = list(range(n)) + list(range(n)) + [n + q for q in range(nd)] + [n + q for q in range(nd)]
    rev = [True] * n + [False] * nd
    sp = []
    for E, S, Q in conv:
        for s in (E, S, Q, f"{E}:{S}"):
            if s not in sp: sp.append(s)
    return conv, rung, rev, sp


def sens(n, j, reg, conv, rung, rev, sp):
    ix = {s: i for i, s in enumerate(sp)}; N = len(sp); nr = max(rung) + 1; nv = N + nr
    base = []
    for c, (E, S, Q) in enumerate(conv):
        C = f"{E}:{S}"; rg = rung[c]; rv = rev[rg]
        for step, mode in (("bind", reg[2 * c]), ("cat", reg[2 * c + 1])):
            r_ = np.zeros(nv)
            other = S if step == "bind" else Q
            if mode == "e": r_[ix[C]] = 1; r_[ix[E]] -= 1; r_[ix[other]] -= 1
            else:
                left_side = (step == "bind") != rv          # fwd bind / rev cat: reactant side E + S (or E + Q)
                if left_side: r_[ix[E]] += 1; r_[ix[other]] += 1
                else: r_[ix[C]] += 1
                r_[N + rg] = -1
            base.append(r_)
    cols = []
    for zE, zP in ((1, 0), (0, 1)):
        rows = list(base); rhs = [0] * len(base)
        for s_, v in (("A0", 0), (f"A{n}:B{ND-1}", 0), ("E1", zE), ("P", zP)):
            r_ = np.zeros(nv); r_[ix[s_]] = 1; rows.append(r_); rhs.append(v)
        A = np.array(rows); b = np.array(rhs, float)
        if np.linalg.matrix_rank(A) < nv: return None
        x, *_ = np.linalg.lstsq(A, b, rcond=None)
        if np.abs(A @ x - b).max() > 1e-8: return None
        cols.append([x[ix[f"E1:A{j}"]], x[ix[f"P:B{ND}"]]])
    return np.array(cols).T                                    # rows: E1:Aj, P:B1 ; cols: z_E1, z_P


if __name__ == "__main__":
    n = int(sys.argv[1]); j = int(sys.argv[2]) if len(sys.argv) > 2 else n - 1
    ND = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    conv, rung, rev, sp = build(n); R = 2 * len(conv)
    best = (-np.inf, None, None); cnt = 0
    for reg in itertools.product("ie", repeat=R):
        s = sens(n, j, reg, conv, rung, rev, sp)
        if s is None: continue
        cnt += 1
        tr, de = np.trace(s), np.linalg.det(s)
        disc = tr * tr - 4 * de
        if disc < 0: continue
        root = (-tr + np.sqrt(disc)) / 2                      # largest root of W^2 + tr W + det
        if root > best[0] + 1e-9: best = (root, reg, s)
    b_, c_ = -np.trace(best[2]), -np.linalg.det(best[2])
    print(f"n_up={n}, j={j}: {cnt} solvable patterns; max root {best[0]:.6f};  polynomial W^2 - {b_:.4g} W - {c_:.4g};  "
          f"formula W^2 - {2*n-2+j} W - {2*(n+j)};  pattern {''.join(best[1])}")
    print("   s =", np.round(best[2], 6).tolist())
