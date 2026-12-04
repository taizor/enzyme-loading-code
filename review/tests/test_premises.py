"""Negative tests of verify_premises.py, sections TOP (P145_par) and S112 (v2.11).

    python3 review/tests/test_premises.py

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message). 
Since v2.12 the cases run through tests/dmg.py: a source damage must be exercised (probe on the damaged lines).
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, data, ver, main
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json', 'certificates/generator_cones.json']




def setdom(key, val):
    def fn(d):
        d['domains']['gen'][key] = val
    return fn



NONE = []
CASES = [
    ('lower word of two tiers admitted (e1 = E, so e1 = 0 allowed)', NONE,
     lib('c1t.py', 'PP1 = 4 + 2 * E_ + F_; e1 = 1 + E_', 'PP1 = 4 + 2 * E_ + F_; e1 = E_'), 'TOP'),
    ('j = L - 4 (S1 of two tiers) is outside the family', NONE, ver('verify_premises.py', 'low = 3 if j <= L - 5 else 2', 'low = 3'), 'TOP region variables'),
    ('BL1x without the even-T correction', NONE,
     lib('c1t.py', 'return mt * (XL2 * (cv + 1) + ZL2 + cv + 1 - (0 if todd else 1) * cv)', 'return mt * (XL2 * (cv + 1) + ZL2 + cv + 1)'), 'TOP BL1x'),
    ('whole word p with the parity of L - 1 - j reversed', NONE,
     lib('c1t.py', 'kodd = jodd != todd                                      # L - 1 - j odd', 'kodd = jodd == todd'), 'TOP'),
    ('prefix region narrowed (Z\' >= 2)', NONE, lib('c1t.py', 'ZP = 1 + Zt; XP = ZP + 1 + D_', 'ZP = 2 + Zt; XP = ZP + 1 + D_'), 'TOP'),
    ('K3 (even T) above beta - 1', NONE,
     lib('c1t.py', "                return cv * XL + 2 * (av + 1) * (n1 + 1) * ZP + je * 2 * av * (n1 + 1) + jo * 2 * n1 + cv - 2\n            raise ValueError(nm)\n        if name.startswith('Mix'):\n            _, nu, de = name.split(':')\n            lam = flint.fmpq(int(nu), int(de))\n            B = lam * dom('Bj') + (1 - lam) * dom('K3')\n        else:\n            B = dom(name)\n        self.B = B\n        self.Wd = B - 1 + w\n        self.subs = (av, cv, self.Wd, mt)",
         "                return cv * XL + 2 * (av + 1) * (n1 + 1) * ZP * mt * mt + je * 2 * av * (n1 + 1) + jo * 2 * n1 + cv - 2\n            raise ValueError(nm)\n        if name.startswith('Mix'):\n            _, nu, de = name.split(':')\n            lam = flint.fmpq(int(nu), int(de))\n            B = lam * dom('Bj') + (1 - lam) * dom('K3')\n        else:\n            B = dom(name)\n        self.B = B\n        self.Wd = B - 1 + w\n        self.subs = (av, cv, self.Wd, mt)"),
     'TOP K3 <= beta - 1'),
    ('S1 sign rule reversed (sg)', NONE, lib('c1t.py', "        sg = 1 if jodd == todd else -1\n        self.sims = [(-sg * P1,", "        sg = 1 if jodd != todd else -1\n        self.sims = [(-sg * P1,"),
     'TOP: S1 similarity'),
    ('S112: delta with (2 n_L + 3) G', NONE, ver('verify_premises.py', 'delta_e = (2 * cL + 1) * Gs_', 'delta_e = (2 * cL + 3) * Gs_'), 'S112'),
    ('S126: a letter database with a larger offset (X:00/10 offset 2n)', NONE,
     ver("verify_premises.py", "letters36 = sorted(x for x in SL if x != 'uT:')", "SL['X:00/10'] = (SL['X:00/10'][0], 2 * nn, nn) + tuple(SL['X:00/10'][3:])\nletters36 = sorted(x for x in SL if x != 'uT:')"),
     'S126'),
    ('S126: a non-carrier counted as a carrier', NONE,
     ver("verify_premises.py", "CARR = ('C0:10/00', 'C0:10/01')", "CARR = ('C0:10/00', 'C0:10/01', 'X:10/00')"), 'carrier'),
    ('S99: a C0 letter with g = n (step bound g <= n - 1 violated)', NONE,
     ver('verify_premises.py', "    blk = M2_[6:9, 6:9]", "    g_ = nn if nm_ == 'C0:00/10' else g_\n    blk = M2_[6:9, 6:9]"), 'S99'),
    ('S99: a last column with a larger KP ratio (2 n_L + 2)', NONE,
     ver('verify_premises.py', "    k1, k2, k0 = (sp.sympify(e) for e in cv[6:9])", "    k1, k2, k0 = (sp.sympify(e) for e in cv[6:9])\n    k1 = 2 * (nn + 1) if ci == 'last-250' else k1"), 'S99 base'),
    ('S64: a ratio +n letter with offset (n + 2, 0)', NONE,
     ver('verify_premises.py', "    g_, a_, b_ = (sp.sympify(x) for x in SL[nm_][:3])\n    gs = sabs(g_)",
         "    g_, a_, b_ = (sp.sympify(x) for x in SL[nm_][:3])\n    a_ = nn + 2 if nm_ == 'C1:01/10' else a_\n    gs = sabs(g_)"), 'S64 step'),
    ('SHORT: Bj1x without the suffix sum S_{j+1}', NONE,
     lib('short.py', "    for u in range(i + 1, 3):\n        S = S + sz[u]", "    for u in range(i + 2, 3):\n        S = S + sz[u]"), 'SHORT'),
    # v2.12 note: moving plo alone is not a damage (class A): at M = 0, phi = plo, so the two-tier similarity stays a vertex
    ('TOP2: the (C2) family of P145_c2 without the sign sigma = +1', NONE,
     lib('core_d.py', '    for sg in (1, -1):\n        for p_ in (plo, phi):', '    for sg in (-1,):\n        for p_ in (plo, phi):'), 'TOP2'),
    ('S64 base: H_0 without (n0 + 1, -n0) and its mirror', NONE,
     ver('verify_premises.py', "H0 = [(0, 0), (n0_, -n0_), (-n0_, n0_), (1, 0), (0, 1), (n0_ + 1, -n0_), (-n0_, n0_ + 1), (1 - n0_, n0_), (n0_, 1 - n0_)]",
         "H0 = [(0, 0), (n0_, -n0_), (-n0_, n0_), (1, 0), (0, 1), (1 - n0_, n0_), (n0_, 1 - n0_)]"), 'S64 base'),
    ('SIDED: Z_0 = n_0 - 1 (base below the points of H_0)', NONE,
     ver('verify_premises.py', "    F0 = Fsided(False, n0_ + 1, n0_, r)", "    F0 = Fsided(False, n0_ + 1, n0_ - 1, r)"), 'SIDED base'),
    ('SIDED: the larger side on the wrong parity', NONE,
     ver('verify_premises.py', "        larger = poslarger != todd\n        return X * Mx", "        larger = poslarger == todd\n        return X * Mx"), 'SIDED'),
    ('S99: x_8 = W - n_L + 2 (c_kp >= x_8 claim)', NONE,
     ver('verify_premises.py', "check(nn_poly(k0 - (K.W - nn + 1)), f'S99 base: c_kp >= W - n_L + 1", "check(nn_poly(k0 - (K.W - nn + 2)), f'S99 base: c_kp >= W - n_L + 1"), 'x_8'),
]


if __name__ == '__main__':
    sys.exit(main('verify_premises.py', CASES, DATA, sys.argv[1:]))
