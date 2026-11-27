"""Maximise the threshold constant a over limiting regime patterns.
Network (n_up, n_down): A_0..A_nu (kinase E1, phosphatase P), K = A_nu phosphorylates B_0..B_nd, P dephosphorylates.
Each reaction is irreversible ('i') or at equilibrium ('e'); rung fluxes positive (forward) or downstream reversed.
Tangent equations (z = d log x, mu_c = dm_c / j_c per conversion, mu equal for kinase/phosphatase on a rung):
   binding  E + S <-> C :  irr: z_E + z_S = mu_c ;  eq: z_C = z_E + z_S
   catalysis C <-> P + E:  irr: z_C = mu_c ;      eq: z_C = z_E + z_P
   (for a reversed rung the roles of the two sides swap: irr uses the product side)
Constraint: z = 0 on {E1, P:A1, B_end}, z_P = 1  ->  a = -z[P:C*].  Unique solution required."""
import sys, itertools, numpy as np


def build(nu, nd):
    conv = [("E1", f"A{i}", f"A{i+1}") for i in range(nu)] + [("P", f"A{i+1}", f"A{i}") for i in range(nu)]
    K = f"A{nu}"
    conv += [(K, f"B{j}", f"B{j+1}") for j in range(nd)] + [("P", f"B{j+1}", f"B{j}") for j in range(nd)]
    rung = list(range(nu)) + list(range(nu)) + [nu + j for j in range(nd)] + [nu + j for j in range(nd)]
    species = []
    for E, S, P in conv:
        for s in (E, S, P, f"{E}:{S}"):
            if s not in species: species.append(s)
    return conv, rung, species


def solve_a(nu, nd, regimes, reverse_down, crit, common):
    conv, rung, sp = build(nu, nd); ix = {s: i for i, s in enumerate(sp)}; n = len(sp); nr = nu + nd
    rows = []; rhs = []
    nvar = n + nr
    def row(): return np.zeros(nvar)
    for c, (E, S, P) in enumerate(conv):
        C = f"{E}:{S}"; rg = rung[c]; rev = reverse_down and rg >= nu
        rb, rcat = regimes[2 * c], regimes[2 * c + 1]
        # binding E + S <-> C
        r_ = row()
        if rb == "e": r_[ix[C]] = 1; r_[ix[E]] -= 1; r_[ix[S]] -= 1
        else:
            if not rev: r_[ix[E]] += 1; r_[ix[S]] += 1; r_[n + rg] = -1
            else: r_[ix[C]] += 1; r_[n + rg] = -1
        rows.append(r_); rhs.append(0)
        # catalysis C <-> P + E
        r_ = row()
        if rcat == "e": r_[ix[C]] = 1; r_[ix[E]] -= 1; r_[ix[P]] -= 1
        else:
            if not rev: r_[ix[C]] += 1; r_[n + rg] = -1
            else: r_[ix[E]] += 1; r_[ix[P]] += 1; r_[n + rg] = -1
        rows.append(r_); rhs.append(0)
    for s in common:
        r_ = row(); r_[ix[s]] = 1; rows.append(r_); rhs.append(0)
    r_ = row(); r_[ix["P"]] = 1; rows.append(r_); rhs.append(1)
    A = np.array(rows); b = np.array(rhs, float)
    if np.linalg.matrix_rank(A) < nvar: return None
    sol, res, rk, _ = np.linalg.lstsq(A, b, rcond=None)
    if np.abs(A @ sol - b).max() > 1e-8: return None
    return -sol[ix[crit]]


if __name__ == "__main__":
    nu, nd = int(sys.argv[1]), int(sys.argv[2])
    conv, rung, sp = build(nu, nd); R = 2 * len(conv)
    for fam, rev, crit, end in (("forward", False, f"P:B{nd}", "B0"), ("reversed", True, "P:B1", f"B{nd}")):
        best = (-np.inf, None); count = 0
        for reg in itertools.product("ie", repeat=R):
            a = solve_a(nu, nd, reg, rev, crit, ["E1", "P:A1", end])
            if a is None: continue
            count += 1
            if a > best[0] + 1e-9: best = (a, reg)
        print(f"(n_up, n_down) = ({nu},{nd}) {fam:8s}: {count} solvable patterns, max a = {best[0]:.6g}  "
              f"(formula n_d(n_u+2)-1 = {nd*(nu+2)-1});  pattern {''.join(best[1]) if best[1] else None}", flush=True)
