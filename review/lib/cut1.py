"""The cut L - 1 (Propositions S137, S139): X, Z, Pi at the tiers L - 2 and L - 1 from the region of lib/uparts.py, and the dead
chains of DEAD-BELLMAN ended at the cut L - 1 (+ M on the tiers of the parity of L - 1, - m on the others)."""
import uparts as U
import deadparts as D


def levels(f, fa, fb, todd):
    """(X, Z, Pi) at L - 2 and at L - 1; the tier L - 2 = T + 1 is odd iff T is even, L - 1 = T + 2 has the parity of T"""
    X2 = (fa + 1) * f['Xp'] + (0 if todd else fa)
    Z2 = (fa + 1) * f['Zp'] + (fa if todd else 0)
    P2 = (fa + 1) * f['Pp']
    X3 = (fb + 1) * X2 + (fb if todd else 0)
    Z3 = (fb + 1) * Z2 + (0 if todd else fb)
    return (X2, Z2, P2), (X3, Z3, (fb + 1) * P2)


def dead_chains_cut(f, fa, fb, todd, Mx, mn):
    """region of lib/uparts: the chains from the stop tiers 0, L - 2, L - 1 (each stop bound a separate term)"""
    (X2, Z2, P2), _ = levels(f, fa, fb, todd)
    Lam0 = 1 + U.S0 + U.S1
    Es, Eo = (U.S0, U.S1) if todd else (U.S1, U.S0)
    out = [('tau=0', (fb + 1) * ((fa + 1) * D.chain0(Lam0, 1 + U.N0, Es, Eo, Mx, mn) - fa * mn) + fb * Mx)]
    for st in D.stops(Mx, mn, f['Xp'], f['Pp'], 1 if todd == 0 else 0):        # stop on L - 2, previous tier T
        out.append(('tau=L-2', (fb + 1) * fa * st + fb * Mx))
    for st in D.stops(Mx, mn, X2, P2, 1 if todd == 1 else 0):                   # stop on L - 1, previous tier L - 2
        out.append(('tau=L-1', fb * st))
    return out


def dead_chains_tau(f2, fa2, fb2, Mx, mn, tauodd):
    """tau variables: stop on 1 <= tau <= T, chain over the segment (E1 the tiers of the parity of T), then L - 2 and L - 1"""
    return [(f'tau{tauodd}', (fb2 + 1) * ((fa2 + 1) * D.chain_tau(f2['Lam'], f2['nu'], st, D.E1, D.E2, Mx, mn) - fa2 * mn) + fb2 * Mx)
            for st in D.stops(Mx, mn, f2['Xm1'], f2['Pim1'], tauodd)]
