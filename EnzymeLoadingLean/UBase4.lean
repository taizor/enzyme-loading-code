/-
  Phase 19: (C1) of the 4 base classes that keep a batch certificate (U classes 1580, 1631, 870, 1439; the entries
  U041-U044 of the Phase 02 batch, checked in UBase4Data).
  * `C1_of`: (C1) on every piece, both parities (`entry_sound`);
  * `C1U_1580`, ...: (C1) of the 4 U classes on every actual path with W ≥ W* (`EL.U44.C1U_of_aligned`, with the tail
    pair and the U class of each entry checked by `uMatch` and `ok44`).
-/
import EnzymeLoadingLean.UBase4Data

namespace EL.UBase4
open EL EL.S88 EL.S88.Batch EL.Tails EL.U44 EL.Path


theorem C1_of (e : UEntry) (hF : sfExp cacheF e.d = e.sfF) (hT : sfExp cacheT e.d = e.sfT) (hok : entryOK e = true) :
    ∀ (todd : Bool) (k : Nat), k < 8 → ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
      (∀ g ∈ (stmt (uOf e.d) todd k).2, 0 ≤ g.eval x) → 0 ≤ (stmt (uOf e.d) todd k).1.eval x :=
  fun todd k hk x hx hB => entry_sound e hF hT hok todd k hk x hx hB

variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW

theorem C1U_1580 : EL.S88Asm.C1U n W m 1580 :=
  EL.U44.C1U_of_aligned n hn m W hW e041.d (C1_of e041 sfF041 sfT041 ok041) (632, 247) ((129, 18), 1581)
    (by decide +kernel) (by decide +kernel)

theorem C1U_1631 : EL.S88Asm.C1U n W m 1631 :=
  EL.U44.C1U_of_aligned n hn m W hW e042.d (C1_of e042 sfF042 sfT042 ok042) (636, 247) ((133, 18), 1632)
    (by decide +kernel) (by decide +kernel)

theorem C1U_870 : EL.S88Asm.C1U n W m 870 :=
  EL.U44.C1U_of_aligned n hn m W hW e043.d (C1_of e043 sfF043 sfT043 ok043) (560, 181) ((82, 12), 871)
    (by decide +kernel) (by decide +kernel)

theorem C1U_1439 : EL.S88Asm.C1U n W m 1439 :=
  EL.U44.C1U_of_aligned n hn m W hW e044.d (C1_of e044 sfF044 sfT044 ok044) (590, 181) ((111, 12), 1440)
    (by decide +kernel) (by decide +kernel)

end EL.UBase4
