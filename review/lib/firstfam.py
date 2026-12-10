"""v2.28: the 24 first-family tails of the class rising at L - 1 whose U part fails (C1) (Theorem S88, Theorems S71,
S85, Propositions S86, S87), by the classification of the prefixes by their top non-carrier letter (notes/FIRSTFAM.md).

ALIVE   K-alive prefixes (top non-carrier C1, or a first letter with a K part): value >= s_f - h_{L-2}(-s_U) + E_K - |s_c|
        (S88-KTERM), h_{L-2} bounded by the 8 pieces of lib/uparts (PREM-SIDED, U-DIAG) at the tier L - 2; P-alive mirrored.
DEAD    dead prefixes (top non-carrier X or uT, or a dead first letter): value = s_f + s_U.y with y in the dead hull; the
        chain bound of lib/vertex.py with the stop letters restricted to X and uT (below the stop letter: the full hull),
        the first letters at tau = 0 restricted to the dead ones. The carriers of ratio n - 1 and -1 are dominated: the
        dead support G_{t-1}(+-d) >= n (|d_1| + |d_2|) (constant X letters, dead first points), so the ratio -1 carrier is at
        most the chain carrier on the same side, and the ratio n - 1 carrier at most the X letter of ratio n with the same
        offset (G <= h, G >= 0).
F0      the prefixes u_K, u_P (f = 0) give Lambda k_1, Lambda q_2 >= 0 (S88-KP).
"""
import sympy as sp
import core_d as K
import uparts as U
import deadparts as D
import vertex as VX


def dead_tables(SL, db, T):
    dead = set()
    for nm, (g, a_, b_, M1, M2, rid) in SL.items():
        key = (sp.expand(g), sp.expand(a_), sp.expand(b_))
        if nm.startswith('X:') or nm.startswith('uT'):
            dead.add(key)
    h0 = []
    for r in db['types']['first']:
        E = K.s53(r)
        v = [sp.expand(sp.sympify(E.get(('001001', c_), 0))) for c_ in K.L1]
        if v[0] == 1 and all(x == 0 for x in v[3:9]):
            h0.append((0, v[1], v[2]))
    return sorted(dead, key=str), h0


def lvl2(f, fa, todd):
    """X, Z, Pi at the tier L - 2 and the parity of that tier (as in verify_s88.py)"""
    return (fa + 1) * f['Xp'] + (0 if todd else fa), (fa + 1) * f['Zp'] + (fa if todd else 0), (fa + 1) * f['Pp'], 1 - todd


def alive(u, row, sub_u, t4=True):
    """the alive inequalities for the U part u and the K row (s_c, k_1, k_2) (or the mirrored P row (p, q_2, q_1)):
    per parity and piece of h_{L-2}: s_f - bound + E - |s_c| >= 0"""
    fa, fb, fc = sub_u
    for todd in (0, 1):
        f = U.forms(fa, fb, fc, todd)
        G = f['G'] + ([U.S0 - 10, U.S1 - 5] if t4 else [])
        sf, s1, s2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in u)
        sc, k1, k2 = (U.tofl(x, fa, fb, fc, f['fW']) for x in row)
        X2, Z2, P2, par2 = lvl2(f, fa, todd)
        E = D.alive_E(k1, U.absp(k2), f['fW'], P2)
        for pn, bnd, pc in U.pieces(-s1, -s2, X2, Z2, P2, par2):
            yield ((todd, pn), sf - bnd + E - U.absp(sc), G, pc)
