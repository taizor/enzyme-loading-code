"""Phase 19: the 4 batch entries needed as base classes of the cone reduction (U041-U044, U classes 1580, 1631, 870,
1439), copied from the Phase 02 batch (EnzymeLoadingLean/Batch/Data5, Sf5, SfProof5, Check5) and the hints of
TailsBatch/U44, into EnzymeLoadingLean/UBase4Data.lean and UBase4.lean.  Untrusted: every item is rechecked by the kernel.
Usage: python3 gen_base4.py <repo>"""
import re, sys
R = sys.argv[1] + '/EnzymeLoadingLean/'
IDS = ['U041', 'U042', 'U043', 'U044']; K = {'U041': 35, 'U042': 36, 'U043': 37, 'U044': 38}
def lines(f, pred): return [l for l in open(R + f).read().split('\n') if pred(l)]
def ren(t):
    for u in IDS:
        n = u[1:]
        t = re.sub(r'\b%sd\b' % u, 'd' + n, t); t = re.sub(r'\b%sms\b' % u, 'ms' + n, t)
        t = re.sub(r'\bsfF_%s\b' % u, 'sfF' + n, t); t = re.sub(r'\bsfT_%s\b' % u, 'sfT' + n, t)
        t = re.sub(r'\bp_%s_' % u, 'p%s_' % n, t); t = re.sub(r'\bok_%s\b' % u, 'ok' + n, t)
        t = re.sub(r'(?<!")\b%s\b(?!")' % u, 'e' + n, t)
    return t
def grab(f, start):  # a declaration starting with `start`, up to the next blank line or declaration
    src = open(R + f).read().split('\n'); out = []; on = False
    for l in src:
        if l.startswith(start): on = True; out.append(l); continue
        if on:
            if l == '' or re.match(r'^(def|theorem|/--|end|namespace)', l): break
            out.append(l)
    assert out, (f, start)
    return '\n'.join(out)
th = re.search(r'def tailHints : List \(Nat × Nat\) := \[(.*?)\]\n', open(R + 'TailsBatch.lean').read(), re.S).group(1)
tH = [tuple(map(int, p)) for p in re.findall(r'\((\d+), (\d+)\)', th)]
h4 = re.search(r'def hint44 : List \(\(Nat × Nat\) × Nat\) := \[(.*?)\]\n\n', open(R + 'U44.lean').read(), re.S).group(1)
hH = [((int(a), int(b)), int(c)) for a, b, c in re.findall(r'\(\((\d+), (\d+)\), (\d+)\)', h4)]
assert len(tH) == 44 and len(hH) == 44
L = ['''/-
  Phase 19: data of the 4 base classes of the cone reduction that keep a batch certificate (U classes 1580, 1631, 870, 1439:
  the entries U041-U044 of the Phase 02 batch), with only what they need.
  Data and s_f expansions of the 4 entries and their 16 strict certificates each (copied from the batch by
  converter/s88_base/gen_base4.py; every item is rechecked by the kernel).  (C1) of the 4 classes: UBase4.
-/
import EnzymeLoadingLean.UAlign

namespace EL.UBase4
open EL EL.S88 EL.S88.Batch EL.Tails EL.U44

set_option maxRecDepth 200000
''']
for u in IDS:
    L.append(ren(grab('Batch/Data5.lean', 'def %sd ' % u))); L.append(ren(grab('Batch/Data5.lean', 'def %sms ' % u)))
for u in IDS: L.append(ren(grab('Batch/Sf5.lean', 'def %s ' % u)))
L.append('')
for u in IDS:
    L.append(ren(grab('Batch/SfProof5.lean', 'theorem sfF_%s ' % u))); L.append(ren(grab('Batch/SfProof5.lean', 'theorem sfT_%s ' % u)))
for u in IDS:
    L.append('')
    for k in range(16): L.append(ren(grab('Batch/Check5.lean', 'theorem p_%s_%d ' % (u, k))))
    L.append(ren(grab('Batch/Check5.lean', 'theorem ok_%s ' % u)))
L.append('end EL.UBase4\n')
open(R + 'UBase4Data.lean', 'w').write('\n'.join(L))
L = ['''/-
  Phase 19: (C1) of the 4 base classes that keep a batch certificate (U classes 1580, 1631, 870, 1439; the entries
  U041-U044 of the Phase 02 batch, checked in UBase4Data).
  * `C1_of`: (C1) on every piece, both parities (`entry_sound`);
  * `C1U_1580`, ...: (C1) of the 4 U classes on every actual path with W ≥ W* (`EL.U44.C1U_of_aligned`, with the tail
    pair and the U class of each entry checked by `uMatch` and `ok44`).
-/
import EnzymeLoadingLean.UBase4Data

namespace EL.UBase4
open EL EL.S88 EL.S88.Batch EL.Tails EL.U44 EL.Path
''']
L.append('''
theorem C1_of (e : UEntry) (hF : sfExp cacheF e.d = e.sfF) (hT : sfExp cacheT e.d = e.sfT) (hok : entryOK e = true) :
    ∀ (todd : Bool) (k : Nat), k < 8 → ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
      (∀ g ∈ (stmt (uOf e.d) todd k).2, 0 ≤ g.eval x) → 0 ≤ (stmt (uOf e.d) todd k).1.eval x :=
  fun todd k hk x hx hB => entry_sound e hF hT hok todd k hk x hx hB

variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW
''')
for u in IDS:
    n = u[1:]; t = tH[K[u]]; q = hH[K[u]]; cls = q[1] - 1
    L.append('''theorem C1U_%d : EL.S88Asm.C1U n W m %d :=
  EL.U44.C1U_of_aligned n hn m W hW e%s.d (C1_of e%s sfF%s sfT%s ok%s) (%d, %d) ((%d, %d), %d)
    (by decide +kernel) (by decide +kernel)
''' % (cls, cls, n, n, n, n, n, t[0], t[1], q[0][0], q[0][1], q[1]))
L.append('end EL.UBase4\n')
open(R + 'UBase4.lean', 'w').write('\n'.join(L))
print([hH[K[u]][1] - 1 for u in IDS])
