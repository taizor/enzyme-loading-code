/-
  Phase 05 (E, F): the bound of every piece of S88Forms.piece is a bound of the actual support function h_{L-2}
  (`piece_bound`), and the actual condition (C1) of Proposition S82,
      s_f - h_{L-2}(-s_U) ≥ 0   at the region point of every actual path with W ≥ W*,
  for U001 (`U001_actual_C1`) and the 44 certified U parts (`batch44_actual_C1`), both parities, every length T ≥ 4.
  h_{L-2} is the support function of the reachable set of the 37 transcribed letters (EL.S64.Ht); that these letters
  and H_0 are the complete set of maps of the original determinant transfer (Lemma S55 and the generator reduction)
  is NOT proved here.
-/
import EnzymeLoadingLean.Sided
import EnzymeLoadingLean.BothG

namespace EL.S64
open EL EL.S88 EL.Support EL.Cones EL.Path

/-- the real bound of a piece (the same case split as EL.S88.piece) -/
noncomputable def pieceBnd (d1 d2 X Z P : ℝ) (par s1 s2 big : Bool) : ℝ :=
  let m1 := if s1 then d1 else -d1
  let m2 := if s2 then d2 else -d2
  let M := if big then m2 else m1
  let m := if big then m1 else m2
  if s1 != s2 then
    (if (if par then !(if big then s2 else s1) else (if big then s2 else s1)) then X * M + Z * m
     else (X - 1) * M + (Z + 1) * m)
  else (M - m) * (if (if par then !s1 else s1) then X else X - 1) + m * (P - 1)

/-- the three piece constraints m₁, m₂, M - m -/
def pieceCons (d1 d2 : ℝ) (s1 s2 big : Bool) : List ℝ :=
  let m1 := if s1 then d1 else -d1
  let m2 := if s2 then d2 else -d2
  [m1, m2, (if big then m2 else m1) - (if big then m1 else m2)]

theorem piece_eval (d1 d2 Xe Ze Pe : Expr) (par s1 s2 big : Bool) (x : Nat → ℝ) :
    (piece d1 d2 Xe Ze Pe par s1 s2 big).1.eval x =
        pieceBnd (d1.eval x) (d2.eval x) (Xe.eval x) (Ze.eval x) (Pe.eval x) par s1 s2 big ∧
      (piece d1 d2 Xe Ze Pe par s1 s2 big).2.map (Expr.eval x) = pieceCons (d1.eval x) (d2.eval x) s1 s2 big := by
  cases par <;> cases s1 <;> cases s2 <;> cases big <;> simp [piece, pieceBnd, pieceCons, sgn]

theorem hT_comb (n : ℕ → ℝ) (t : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (e f : Row) :
    hT n t (a • e + b • f) ≤ a * hT n t e + b * hT n t f := by
  unfold hT
  rw [← h_smul _ _ a ha, ← h_smul _ _ b hb]; exact h_add_le _ _ _ _

/-- mixed signs: the sided bound F_t is the bound of the piece -/
theorem mixed_ftf (X Z P d1 d2 : ℝ) (p : Bool) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z)
    (hc : ∀ c ∈ pieceCons d1 d2 false true false, 0 ≤ c) : Fs p X Z (d1, d2) ≤ pieceBnd d1 d2 X Z P p false true false := by
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [pieceCons, Bool.false_eq_true, if_false, if_true, ite_true, ite_false] at c1 c2 c3
  simp only [pieceBnd, Fs, FsE]; cases p <;> simp <;> (try simp only [max_def]) <;> split_ifs <;>
    first | nlinarith | (obtain rfl : d1 = 0 := by linarith
                         simp at *; nlinarith) | (obtain rfl : d2 = 0 := by linarith
                                                  simp at *; nlinarith)

theorem mixed_ftt (X Z P d1 d2 : ℝ) (p : Bool) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z)
    (hc : ∀ c ∈ pieceCons d1 d2 false true true, 0 ≤ c) : Fs p X Z (d1, d2) ≤ pieceBnd d1 d2 X Z P p false true true := by
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [pieceCons, Bool.false_eq_true, if_false, if_true, ite_true, ite_false] at c1 c2 c3
  simp only [pieceBnd, Fs, FsE]; cases p <;> simp <;> (try simp only [max_def]) <;> split_ifs <;>
    first | nlinarith | (obtain rfl : d1 = 0 := by linarith
                         simp at *; nlinarith) | (obtain rfl : d2 = 0 := by linarith
                                                  simp at *; nlinarith)

theorem mixed_tff (X Z P d1 d2 : ℝ) (p : Bool) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z)
    (hc : ∀ c ∈ pieceCons d1 d2 true false false, 0 ≤ c) : Fs p X Z (d1, d2) ≤ pieceBnd d1 d2 X Z P p true false false := by
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [pieceCons, Bool.false_eq_true, if_false, if_true, ite_true, ite_false] at c1 c2 c3
  simp only [pieceBnd, Fs, FsE]; cases p <;> simp <;> (try simp only [max_def]) <;> split_ifs <;>
    first | nlinarith | (obtain rfl : d1 = 0 := by linarith
                         simp at *; nlinarith) | (obtain rfl : d2 = 0 := by linarith
                                                  simp at *; nlinarith)

theorem mixed_tft (X Z P d1 d2 : ℝ) (p : Bool) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z)
    (hc : ∀ c ∈ pieceCons d1 d2 true false true, 0 ≤ c) : Fs p X Z (d1, d2) ≤ pieceBnd d1 d2 X Z P p true false true := by
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [pieceCons, Bool.false_eq_true, if_false, if_true, ite_true, ite_false] at c1 c2 c3
  simp only [pieceBnd, Fs, FsE]; cases p <;> simp <;> (try simp only [max_def]) <;> split_ifs <;>
    first | nlinarith | (obtain rfl : d1 = 0 := by linarith
                         simp at *; nlinarith) | (obtain rfl : d2 = 0 := by linarith
                                                  simp at *; nlinarith)

/-- **the support-function bound of the 8 pieces**: at the cut t, under the piece constraints,
h_t(d) ≤ bnd (PREM-SIDED for mixed signs; sublinearity, the axis bounds and DIAG for one sign) -/
theorem piece_bound (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (d1 d2 : ℝ) (s1 s2 big : Bool)
    (hc : ∀ c ∈ pieceCons d1 d2 s1 s2 big, 0 ≤ c) :
    hT n t (d1, d2) ≤ pieceBnd d1 d2 (XT n t) (ZT n t) (PiT n t) (decide (Odd t)) s1 s2 big := by
  have hsd := prem_sided n hn t (d1, d2)
  obtain ⟨ax1, ax2, ax3, ax4⟩ := axis_bound n hn t
  obtain ⟨dg1, dg2⟩ := diag n hn t
  obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
  have c1 := hc _ (List.mem_cons_self ..)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  generalize hp : decide (Odd t) = p at hsd ax1 ax2 ax3 ax4
  cases s1 <;> cases s2 <;> cases big <;> simp only [Bool.false_eq_true, if_false, if_true, ite_true, ite_false]
    at c1 c2 c3 ⊢
  -- (s1, s2, big) = (f, f, f), (f, f, t): one sign, negative components
  · have e : ((d1, d2) : Row) = (-d1 + d2) • ((-1, 0) : Row) + (-d2) • ((-1, -1) : Row) := by ext <;> simp <;> ring
    rw [e]; refine le_trans (hT_comb n t _ _ (by linarith) c2 _ _) ?_
    simp only [pieceBnd]; cases p <;> simp at ax3 ⊢ <;> nlinarith [mul_le_mul_of_nonneg_left ax3 (by linarith : 0 ≤ -d1 + d2)]
  · have e : ((d1, d2) : Row) = (-d2 + d1) • ((0, -1) : Row) + (-d1) • ((-1, -1) : Row) := by ext <;> simp <;> ring
    rw [e]; refine le_trans (hT_comb n t _ _ (by linarith) c1 _ _) ?_
    simp only [pieceBnd]; cases p <;> simp at ax4 ⊢ <;> nlinarith [mul_le_mul_of_nonneg_left ax4 (by linarith : 0 ≤ -d2 + d1)]
  -- (f, t, f), (f, t, t), (t, f, f), (t, f, t): mixed signs, PREM-SIDED
  · exact le_trans hsd (mixed_ftf _ _ _ d1 d2 p hZ hXZ hc)
  · exact le_trans hsd (mixed_ftt _ _ _ d1 d2 p hZ hXZ hc)
  · exact le_trans hsd (mixed_tff _ _ _ d1 d2 p hZ hXZ hc)
  · exact le_trans hsd (mixed_tft _ _ _ d1 d2 p hZ hXZ hc)
  -- (t, t, f), (t, t, t): one sign, positive components
  · have e : ((d1, d2) : Row) = (d1 - d2) • ((1, 0) : Row) + d2 • ((1, 1) : Row) := by ext <;> simp <;> ring
    rw [e]; refine le_trans (hT_comb n t _ _ (by linarith) c2 _ _) ?_
    simp only [pieceBnd]; cases p <;> simp at ax1 ⊢ <;> nlinarith [mul_le_mul_of_nonneg_left ax1 (by linarith : 0 ≤ d1 - d2)]
  · have e : ((d1, d2) : Row) = (d2 - d1) • ((0, 1) : Row) + d1 • ((1, 1) : Row) := by ext <;> simp <;> ring
    rw [e]; refine le_trans (hT_comb n t _ _ (by linarith) c1 _ _) ?_
    simp only [pieceBnd]; cases p <;> simp at ax2 ⊢ <;> nlinarith [mul_le_mul_of_nonneg_left ax2 (by linarith : 0 ≤ d2 - d1)]

/-- **the actual (C1)** for any U part u whose certificate theorem holds (both parities): on every actual path with
T = m + 4 ≥ 4 tiers, sizes ≥ 1 and W ≥ W*, s_f - h_{L-2}(-s_U) ≥ 0 at the region point (L - 2 = m + 1) -/
theorem actual_C1 (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr)
    (hC1 : ∀ todd, ∀ k < 8, ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) → (∀ g ∈ (stmt u todd k).2, 0 ≤ g.eval x) →
      0 ≤ (stmt u todd k).1.eval x)
    (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ (u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
      hT n (m + 1) (-(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
        -(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  set todd := decide (Odd m) with htodd
  set x := regionPt n m W
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  obtain ⟨k, hk, hB, hS⟩ := C1_covered u todd (hC1 todd) x hx hG
  rw [stmt_unfold] at hB hS
  set U := u (1 + A) (1 + B) (1 + C) (formsW todd)
  obtain ⟨eX, eZ, eP⟩ := cut_lvl2 n m W todd htodd
  have epar : (L2 todd).2.2.2 = decide (Odd (m + 1)) := L2_parity m
  simp only [pieceOfIndex] at hB hS
  obtain ⟨eb, ec⟩ := piece_eval (-U.2.1) (-U.2.2) (L2 todd).1 (L2 todd).2.1 (L2 todd).2.2.1 (L2 todd).2.2.2
    (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1) x
  rw [Expr.eval_sub', eb, eX, eZ, eP, epar] at hS
  have hc : ∀ c ∈ pieceCons ((-U.2.1).eval x) ((-U.2.2).eval x) (k / 4 == 0) ((k / 2) % 2 == 0) (k % 2 == 1), 0 ≤ c := by
    rw [← ec]; intro c hc'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc'
    exact hB g (List.mem_append_right _ hg)
  have hb := piece_bound n hn (m + 1) _ _ _ _ _ hc
  simp only [Expr.eval_neg'] at hb hS
  linarith

/-- **U001: the actual (C1)**, both parities, every length -/
theorem U001_actual_C1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ (uKey (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
      hT n (m + 1) (-(uKey (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
        -(uKey (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) :=
  actual_C1 uKey (fun todd k hk x hx hB => upart_C1 todd k hk x hx hB) n hn m W hW

/-- **the 44 certified U parts: the actual (C1)**, both parities, every length -/
theorem batch44_actual_C1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries,
      0 ≤ (uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
        hT n (m + 1) (-(uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
          -(uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  intro e he
  exact actual_C1 (uOf e.d) (fun todd k hk x hx hB => EL.S88.Batch.batch_C1 e he todd k hk x hx hB) n hn m W hW

end EL.S64
