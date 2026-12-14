/-
  Phase 02: batch certification of S88 U parts with the shared expansions.

  An entry is a U part (as data) with its 16 piece certificates (index i = 8 * [T odd] + piece).  `entryOK`
  requires exactly 16 certificates and the strict check of each against the cached statement; `entry_sound`
  turns it into the Phase 01 statement (`stmt`) for both parities and all 8 pieces.
-/
import EnzymeLoadingLean.S88Cache

namespace EL.S88.Batch
open EL EL.S88

structure UEntry where
  id : String
  d : UData
  ms : List (Nat × List (Nat × Nat × Mono))
  /-- stored expansions of s_f for T even / T odd; trusted only through `sfExp cache d = sf` proved per entry -/
  sfF : Poly
  sfT : Poly

def certOf (e : UEntry) (i : Nat) : Cert :=
  certFastS (if i < 8 then cacheF else cacheT) e.d (if i < 8 then e.sfF else e.sfT) (decide (8 ≤ i)) (i % 8)
    (e.ms.getD i (1, [])).1 (e.ms.getD i (1, [])).2

/-- data encoding for the generators (untrusted; see `decodeP`) -/
def encExps : List Nat → Nat
  | [] => 0
  | e :: es => e + 256 * encExps es

def encTerm (t : Int × Mono) : Nat :=
  encExps t.2 + 72057594037927936 * (2 * t.1.natAbs + (if t.1 < 0 then 1 else 0))

def showPolyEnc (p : Poly) : String :=
  "decodeP [" ++ ", ".intercalate (p.map fun t => toString (encTerm t)) ++ "]"

def entryOK (e : UEntry) : Bool :=
  e.ms.length == 16 && (List.range 16).all (fun i => (certOf e i).checkStrict 7)

theorem entryOK_of (e : UEntry) (hl : e.ms.length = 16) (h : ∀ i < 16, (certOf e i).checkStrict 7 = true) :
    entryOK e = true := by
  simp only [entryOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨hl, h⟩

/-- **Batch soundness.** A checked entry proves (C1) for its U part, both parities, all 8 pieces. -/
theorem entry_sound (e : UEntry) (hF : sfExp cacheF e.d = e.sfF) (hT : sfExp cacheT e.d = e.sfT) (h : entryOK e = true) (todd : Bool) (k : Nat) (hk : k < 8) (x : Nat → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hB : ∀ g ∈ (stmt (uOf e.d) todd k).2, 0 ≤ g.eval x) :
    0 ≤ (stmt (uOf e.d) todd k).1.eval x := by
  simp only [entryOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  cases todd
  · have hi := h.2 k (by omega)
    have h1 : (if k < 8 then cacheF else cacheT) = cacheF := if_pos hk
    have h1' : (if k < 8 then e.sfF else e.sfT) = e.sfF := if_pos hk
    have h2 : decide (8 ≤ k) = false := by simp; omega
    have h3 : k % 8 = k := Nat.mod_eq_of_lt hk
    rw [certOf, h1, h1', h2, h3] at hi
    exact fast_C1S cacheF false cacheF_ok e.d e.sfF hF k _ _ hi x hx hB
  · have hi := h.2 (8 + k) (by omega)
    have h1 : (if 8 + k < 8 then cacheF else cacheT) = cacheT := if_neg (by omega)
    have h1' : (if 8 + k < 8 then e.sfF else e.sfT) = e.sfT := if_neg (by omega)
    have h2 : decide (8 ≤ 8 + k) = true := by simp
    have h3 : (8 + k) % 8 = k := by omega
    rw [certOf, h1, h1', h2, h3] at hi
    exact fast_C1S cacheT true cacheT_ok e.d e.sfT hT k _ _ hi x hx hB

/-- the crude family applies to an entry when both parities pass the crude test -/
def crudeEntry (e : UEntry) : Bool := crudeOKS cacheF e.d e.sfF && crudeOKS cacheT e.d e.sfT

theorem crude_entry_sound (e : UEntry) (hF : sfExp cacheF e.d = e.sfF) (hT : sfExp cacheT e.d = e.sfT)
    (h : crudeEntry e = true) (todd : Bool) (k : Nat) (x : Nat → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hB : ∀ g ∈ (stmt (uOf e.d) todd k).2, 0 ≤ g.eval x) :
    0 ≤ (stmt (uOf e.d) todd k).1.eval x := by
  simp only [crudeEntry, Bool.and_eq_true] at h
  cases todd
  · exact crude_family cacheF false cacheF_ok cacheF_aux e.d e.sfF hF h.1 k x hx hB
  · exact crude_family cacheT true cacheT_ok cacheT_aux e.d e.sfT hT h.2 k x hx hB

end EL.S88.Batch
