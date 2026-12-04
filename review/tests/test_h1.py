"""Negative tests of verify_h1.py (Proposition S59, T173, S112W; v2.13).

    python3 review/tests/test_h1.py [description substrings]

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition, and requires a
deliberate rejection (VerificationError with the expected message); a source damage must be exercised (tests/dmg.py).
Cases that need the comparisons stop the layouts early through the damage itself (the first failing layout raises).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dmg import lib, ver, main

DATA = ['research/TIER_LETTER_DATABASE.json']
V = 'verify_h1.py'
CASES = [
    ('internal form with n_L + 1 in place of n_L + 2', [], lib('h1.py', 'beta = ni * (c * M * (nL + 2) + 2 * d * P1) + S', 'beta = ni * (c * M * (nL + 1) + 2 * d * P1) + S'),
     'forms = Theorem 25'),
    ('even last form: f\' over one tier too many', [], lib('h1.py', 'f1 = 1 + self.E(1, 0, Lk - 3)', 'f1 = 1 + self.E(1, 0, Lk - 2)'), 'last forms'),
    ('block with c - d >= 0 only (pr = 2 + 2D + H)', [], lib('h1.py', '        return 4 + 2 * s[1] + s[2]', '        return 2 + 2 * s[1] + s[2]'), 'block layout'),
    ('block offsets of the wrong parity', [], lib('h1.py', '        E[(sg + 1) % 2] = d - s[3]', '        E[(sg + 1) % 2] = d - (1 - s[3])'), 'block layout'),
    ('Fact 2 claimed with c - d >= 3 for blocks', [], ver(V, 'check(h1.nonneg(dn - 1, V3) and h1.nonneg(Pn - 2 * dn - 2, V3)', 'check(h1.nonneg(dn - 1, V3) and h1.nonneg(Pn - 2 * dn - 3, V3)'),
     'Fact 2 induction step'),
    ('comparison direction reversed (sub - full)', [], ver(V, '    db, dd = full[0] - sub[0], full[1] - sub[1]', '    db, dd = sub[0] - full[0], sub[1] - full[1]'), 'Delta beta'),
    ('first tier dropped compared with form k (not k + 1)', [], ver(V, '            tgt = F[k + 1] if k + 1 <= K - 2 else F[\'L\']', '            tgt = F[k] if k <= K - 2 else F[\'L\']'), 'first dropped'),
    ('layouts without the one-tier middle option', [], ver(V, "    opt = lambda name: [[], [tv('s' + name)], [blk(name, 0)], [blk(name, 1)]]", "    opt = lambda name: [[], [blk(name, 0)], [blk(name, 0)], [blk(name, 1)]]"),
     'coverage'),
    ('T173: closed one-tier letters read from the wrong entry', [], ver(V, "        if si == '001001' and so == '111111':", "        if si == '001001' and so == '111110':"), 'T173: 17 first letters'),
    # v2.13 note: a = m1 (m0 + 2) + 1 (two more) is not a damage (class A): the three-tier threshold still exceeds it
    ('T173: the two-tier linear threshold tripled', [], ver(V, 'aa = m1 * (m0 + 2) - 1; bb = m0 * (m1 + 2) - 2; cc = 2 * m0 * (m1 + 1) - 1\n    q = Wv', 'aa = 3 * m1 * (m0 + 2) - 1; bb = m0 * (m1 + 2) - 2; cc = 2 * m0 * (m1 + 1) - 1\n    q = Wv'), 'T173: 3 -> 2'),
    ('S112W: X_{L-1} with E_0 in place of E_1', [], ver(V, '    X = P.pr(0, K - 2) + P.E(1, 0, K - 2)', '    X = P.pr(0, K - 2) + P.E(0, 0, K - 2) + 1'), 'S112W'),
]


if __name__ == '__main__':
    sys.exit(main(V, CASES, DATA, sys.argv[1:]))
