"""Negative tests of verify_premises.py, sections TOP (P145_par) and S112 (v2.11).

    python3 review/tests/test_premises.py

Each case copies the verifier, review/lib and its data to a temporary folder, damages one definition or one datum, and
requires a deliberate rejection (VerificationError with the expected message). 
"""
import json, os, shutil, subprocess, sys, tempfile
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = ['research/TIER_LETTER_DATABASE.json']


def lib(fname, a, b):
    def f(T):
        p = os.path.join(T, 'lib', fname); s = open(p).read()
        assert a in s, f'test setup: {a[:70]}'
        open(p, 'w').write(s.replace(a, b, 1))
    return f


def data(fname, fn):
    def f(T):
        p = os.path.join(T, fname); d = json.load(open(p)); fn(d); json.dump(d, open(p, 'w'))
    return f


def setdom(key, val):
    def fn(d):
        d['domains']['gen'][key] = val
    return fn


def ver(a, b):
    def f(T):
        p = os.path.join(T, 'verifiers', 'verify_premises.py'); s = open(p).read()
        assert a in s, f'test setup: {a[:70]}'
        open(p, 'w').write(s.replace(a, b, 1))
    return f


NONE = []
CASES = [
    ('lower word of two tiers admitted (e1 = E, so e1 = 0 allowed)', NONE,
     lib('c1t.py', 'PP1 = 4 + 2 * E_ + F_; e1 = 1 + E_', 'PP1 = 4 + 2 * E_ + F_; e1 = E_'), 'TOP'),
    ('j = L - 4 (S1 of two tiers) is outside the family', NONE, ver('low = 3 if j <= L - 5 else 2', 'low = 3'), 'TOP region variables'),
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
    ('S112: delta with (2 n_L + 3) G', NONE, ver('delta_e = (2 * cL + 1) * Gs_', 'delta_e = (2 * cL + 3) * Gs_'), 'S112'),
    ('S126: a letter database with a larger offset (X:00/10 offset 2n)', NONE,
     ver("letters36 = sorted(x for x in SL if x != 'uT:')", "SL['X:00/10'] = (SL['X:00/10'][0], 2 * nn, nn) + tuple(SL['X:00/10'][3:])\nletters36 = sorted(x for x in SL if x != 'uT:')"),
     'S126'),
    ('S126: a non-carrier counted as a carrier', NONE,
     ver("CARR = ('C0:10/00', 'C0:10/01')", "CARR = ('C0:10/00', 'C0:10/01', 'X:10/00')"), 'carrier'),
]


def run(case):
    desc, args, damage, msg = case
    T = tempfile.mkdtemp()
    try:
        for d in ('verifiers', 'lib', 'research', 'certificates', 'out'):
            os.makedirs(os.path.join(T, d))
        shutil.copy(os.path.join(R_, 'verifiers', 'verify_premises.py'), os.path.join(T, 'verifiers'))
        for f in os.listdir(os.path.join(R_, 'lib')):
            if f.endswith('.py'):
                shutil.copy(os.path.join(R_, 'lib', f), os.path.join(T, 'lib'))
        for f in DATA:
            shutil.copy(os.path.join(R_, f), os.path.join(T, f))
        damage(T)
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(T, 'verifiers', 'verify_premises.py')] + args,
                           capture_output=True, text=True, timeout=3600)
        out = r.stdout + r.stderr
        return r.returncode != 0 and 'VerificationError' in out and msg in out, out
    finally:
        shutil.rmtree(T)


if __name__ == '__main__':
    bad = 0
    for c in CASES:
        ok, out = run(c)
        bad += not ok
        print(f'{"REJECTED (ok)" if ok else "NOT REJECTED"}  {c[0]}', flush=True)
        if not ok:
            print(out[-600:])
    print(f'\n{len(CASES) - bad} of {len(CASES)} damaged inputs rejected')
    sys.exit(1 if bad else 0)
