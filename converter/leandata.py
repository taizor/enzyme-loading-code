"""Phase 11 (A3): read the U parts of the 1,716 U classes directly from the Lean data of the repository
(TailData.lean: clsTailC, uRepC; TailPart.lean: uModeC; U44.lean; ULowData.lean), with the same decoding as Lean
(decK, decZ, dig, ct).  No temporary files are used.  Python results are never premises of the Lean proofs."""
import re, ast

def _defs(path, prefix):
    src = open(path).read(); out = {}
    for m in re.finditer(r'^def (%s_\d+) : [^:]*?:= (\[.*?\])\s*$' % prefix, src, re.M | re.S):
        out[m.group(1)] = ast.literal_eval(m.group(2))
    return out

def chunked(path, prefix, n):
    d = _defs(path, prefix); return [d['%s_%d' % (prefix, j)] for j in range(n)]

def gd(C, k, dflt): 
    c = C[k // 100] if k // 100 < len(C) else []
    return c[k % 100] if k % 100 < len(c) else dflt

def decZ(n): return -(n // 2) if n % 2 == 1 else n // 2
def decK(n): return (decZ(n // 4096), n % 4096)
def dig(k, v): return k // 16 ** v % 16

class Repo:
    def __init__(self, repo):
        L = repo + '/EnzymeLoadingLean/'
        self.clsTail = chunked(L + 'TailData.lean', 'clsTail', 30)
        self.uRep = chunked(L + 'TailData.lean', 'uRep', 18)
        self.modes = sum(chunked(L + 'TailPart.lean', 'uMode', 18), [])
        assert len(self.modes) == 1716
        src = open(L + 'U44.lean').read()
        m = re.search(r'def hint44 : List \(\(Nat × Nat\) × Nat\) := \[(.*?)\]\n', src, re.S)
        self.s44 = [int(x) - 1 for x in re.findall(r'\),\s*(\d+)\)', m.group(1))]
        ud = open(L + 'ULowData.lean').read()
        self.passList = [int(x) for l in ud.splitlines() if l.startswith('def ch_') for x in re.findall(r'\d+', l.split(':=')[1])]
        rd = open(L + 'RemSetData.lean').read()
        self.lab = ast.literal_eval(re.search(r'def lab : List Nat := (\[.*?\])', rd).group(1))
    def ct(self, k): return [[decK(x) for x in comp] for comp in gd(self.clsTail, k, [])]
    def upart(self, u):
        """(s_f, s1, s2) of the U class u as KPoly lists [(coeff, key)]; key = b-exp + 16 c-exp + 256 W-exp"""
        t = self.ct(gd(self.uRep, u, 0)); return (t[0], t[1], t[2])
    def remaining(self): return [u for u in range(1716) if self.lab[u] == 4]

def kpoly_sympy(p, b, c, W):
    return sum(co * b ** dig(k, 0) * c ** dig(k, 1) * W ** dig(k, 2) for co, k in p)
