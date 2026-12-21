/-
  Phase 25: Proposition S150 for two tiers by the Kronecker test.

  A two-tier generator pair through level l has the value Σ_k F(s, k) E(k, final), an expression `tree2` of tier
  factors.  Pairs whose shifts do not match the levels give 0 (`gen2_zero`); the others are tested at the Kronecker
  point: closed pieces with the ambient bound B2C (8 × 42 + 23 × 33 pairs), open pieces with the S60 bound B2O and
  only the 18 + 42 extreme start rows (`row_comb_nonneg`; 18 × 42 + 42 × 33 pairs).  This replaces the polynomial
  expansion of Phase 23 (about 5 minutes of kernel time).
-/
import EnzymeLoadingLean.ShortRow
import EnzymeLoadingLean.Short2O

set_option Elab.async false

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron EL.Path

/-! ## two-tier expressions -/

def tree2 (s r : List Poly) : KE := sumKE (List.zipWith (fun sk rk => KE.mul (.fac 0 sk) (.fac 1 rk)) s r)

theorem evR_tree2 (y : Nat → Nat → ℝ) (s r : List Poly) :
    evR y (tree2 s r) = (List.zipWith (fun sk rk => Poly.eval (y 0) sk * Poly.eval (y 1) rk) s r).sum := by
  unfold tree2; rw [evR_sumKE, List.map_zipWith]; rfl

theorem dg_tree2 (s r : List Poly) (hs : ∀ p ∈ s, mdeg p ≤ 3) (hr : ∀ p ∈ r, mdeg p ≤ 3) : dg (tree2 s r) ≤ 6 := by
  unfold tree2
  refine dg_sumKE_le _ _ (fun e he => ?_)
  obtain ⟨sk, hsk, rk, hrk, rfl⟩ := mem_zipWith' he
  exact Nat.add_le_add (hs sk hsk) (hr rk hrk)

theorem nA_tree2 (img : Nat → List Poly) (s r : List Poly) (A0 A1 : Nat) (hs : ∀ p ∈ s, nA img (.fac 0 p) ≤ A0)
    (hr : ∀ p ∈ r, nA img (.fac 1 p) ≤ A1) (hls : s.length ≤ 9) : nA img (tree2 s r) ≤ 9 * (A0 * A1) := by
  unfold tree2; rw [nA_sumKE]
  refine le_trans (sum_le_of_le _ (A0 * A1) (fun a ha => ?_)) ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨sk, hsk, rk, hrk, rfl⟩ := mem_zipWith' he
    exact Nat.mul_le_mul (hs sk hsk) (hr rk hrk)
  · simp only [List.length_map, List.length_zipWith]
    exact Nat.mul_le_mul_right _ (le_trans (min_le_left _ _) hls)

theorem gen2_val (t0 g0 g1 l : Nat) (st : Fin 20) (n0 n1 W : ℝ) :
    (mat (letterOf t0 g0) n0 W * Pr l * mat (letterOf 2 g1) n1 W) st 19 =
    evR (fun t => xs (if t % 3 = 0 then n0 else n1) W) (tree2 (sL t0 st.val g0 l) (rL g1 l)) := by
  rw [evR_tree2, proj_entry, sum_lev]
  unfold sL rL
  rw [List.zipWith_map, List.zipWith_self]
  simp [mat, ev]

theorem levF_len (l : Nat) : (levF l).length ≤ 9 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l by omega) with rfl | rfl | rfl | rfl | h4
  · decide
  · decide
  · decide
  · decide
  · rw [show levF l = [] from List.filter_eq_nil_iff.2 (fun k _ => by
      have := levN_le k.val; simp only [beq_iff_eq]; omega)]; simp

/-- the Kronecker test of a pair at real sizes n_0, n_1 ≥ 1 and W ≥ B(n − 1) -/
theorem pair_nonneg (B : Poly) (hB : linB B = true) (t0 g0 g1 l A0 A1 : Nat) (st : Fin 20)
    (h0 : entOK t0 (yB B) A0 = true) (h1 : entOK 2 (yB B) A1 = true) (hg0 : g0 ∈ gensOf t0) (hg1 : g1 ∈ gensOf 2)
    (hA : 9 * (A0 * A1) < 2 ^ 63)
    (hchk : kronOK 10 64 (evZ (ptK (WXof B)) (tree2 (sL t0 st.val g0 l) (rL g1 l))) = true)
    (n0 n1 W : ℝ) (hn0 : 1 ≤ n0) (hn1 : 1 ≤ n1)
    (hW : Poly.eval (fun i => (if i = 0 then n0 else if i = 1 then n1 else 1) - 1) B ≤ W) :
    0 ≤ (mat (letterOf t0 g0) n0 W * Pr l * mat (letterOf 2 g1) n1 W) st 19 := by
  set n : ℕ → ℝ := fun i => if i = 0 then n0 else if i = 1 then n1 else 1
  have hn : ∀ t, 1 ≤ n t := fun t => by simp only [n]; split_ifs <;> linarith
  have hdg : dg (tree2 (sL t0 st.val g0 l) (rL g1 l)) ≤ 6 := dg_tree2 _ _
    (fun p hp => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp; exact (entOK_sound _ _ _ h0 g0 hg0 _ _).1)
    (fun p hp => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp; exact (entOK_sound _ _ _ h1 g1 hg1 _ _).1)
  have hnA : nA (imgB B) (tree2 (sL t0 st.val g0 l) (rL g1 l)) ≤ 9 * (A0 * A1) := nA_tree2 _ _ _ A0 A1
    (fun p hp => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp; simp only [nA]; rw [yB_eq]
                    exact (entOK_sound _ _ _ h0 g0 hg0 _ _).2)
    (fun p hp => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp; simp only [nA]; rw [yB_eq]
                    exact (entOK_sound _ _ _ h1 g1 hg1 _ _).2)
    (by simp only [sL, List.length_map]; exact levF_len l)
  have h := kron_at B hB _ (by omega) (by omega) hchk n hn W hW
  rw [gen2_val, evR_tree2]; rw [evR_tree2] at h
  simpa [n] using h

theorem gen2_zero (t0 : Nat) (ht0 : t0 < 3) (g0 g1 l : Nat) (st : Fin 20) (hg0 : g0 ∈ gensOf t0)
    (hg1 : g1 ∈ gensOf 2) (n0 n1 W : ℝ)
    (hs : shOf (letterOf t0 g0) ≠ (l : ℤ) - levN st.val ∨ shOf (letterOf 2 g1) ≠ 3 - (l : ℤ)) :
    (mat (letterOf t0 g0) n0 W * Pr l * mat (letterOf 2 g1) n1 W) st 19 = 0 := by
  have hm0 := letterOf_mem t0 ht0 g0 (gens_lt t0 ht0 g0 hg0)
  have hm1 := letterOf_mem 2 (by norm_num) g1 (gens_lt 2 (by norm_num) g1 hg1)
  rw [proj_entry]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  split_ifs with hk
  · by_contra hne
    have a0 : mat (letterOf t0 g0) n0 W st k ≠ 0 := fun h => hne (by rw [h]; ring)
    have a1 : mat (letterOf 2 g1) n1 W k 19 ≠ 0 := fun h => hne (by rw [h]; ring)
    have e0 := mat_ne_shift t0 ht0 _ hm0 n0 W st k a0
    have e1 := mat_ne_shift 2 (by norm_num) _ hm1 n1 W k 19 a1
    have l19 : levN (19 : Fin 20).val = 3 := by decide
    rw [hk] at e0 e1; rw [l19] at e1
    rcases hs with h | h <;> apply h <;> push_cast at e0 e1 ⊢ <;> linarith
  · rfl

/-! ## closed pieces -/

theorem linB2C : linB B2C = true := by decide
theorem entB2C : entOK 0 (yB B2C) 1024 = true ∧ entOK 2 (yB B2C) 32000 = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

def ok2CK (l : Nat) : Bool := (shiftG 0 ((l : Int) - 1)).all (fun g0 => (shiftG 2 (3 - (l : Int))).all (fun g1 =>
  kronOK 10 64 (evZ (ptK (WXof B2C)) (tree2 (sL 0 1 g0 l) (rL g1 l)))))

set_option maxRecDepth 100000 in
theorem ok2CK_1 : ok2CK 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2CK_2 : ok2CK 2 = true := by decide +kernel

/-- **Proposition S150, closed paths of two tiers** (with the bound of an ambient path of three tiers) -/
theorem closed2 (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (hW : 3 * (N 0 : ℝ) * (N 1 + 1) + 2 * N 1 - 1 ≤ W) (w : ℕ → ℕ) (hv : Valid true 2 w) (hc : Connected true 2 w) :
    0 ≤ val true 2 N W w := by
  have h0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  have h1 : (1 : ℝ) ≤ N 1 := by exact_mod_cast hN 1
  refine piece2 true N hN W (by nlinarith) (by nlinarith) (fun g0 hg0 g1 hg1 l hl => ?_) w hv hc
  have ht : tierType true 2 0 = 0 := by decide
  rw [ht] at hg0 ⊢
  by_cases hs : shOf (letterOf 0 g0) = (l : ℤ) - 1 ∧ shOf (letterOf 2 g1) = 3 - (l : ℤ)
  · have hok : ok2CK l = true := by rcases hl with rfl | rfl; exacts [ok2CK_1, ok2CK_2]
    have h := List.all_eq_true.1 (List.all_eq_true.1 hok g0 (List.mem_filter.2 ⟨hg0, by simp [hs.1]⟩)) g1
      (List.mem_filter.2 ⟨hg1, by simp [hs.2]⟩)
    exact pair_nonneg B2C linB2C 0 g0 g1 l 1024 32000 1 entB2C.1 entB2C.2 hg0 hg1 (by norm_num) h _ _ W h0 h1
      (by simp [B2C, Poly.eval, monoEval]; linarith)
  · have hlev : levN (1 : Fin 20).val = 1 := by decide
    rw [show startSt true = 1 from rfl, gen2_zero 0 (by norm_num) g0 g1 l 1 hg0 hg1 _ _ W (by
      rw [hlev]; push_cast; by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩)]

/-! ## open pieces -/

theorem linB2O : linB B2O = true := by decide
theorem entB2O : entOK 1 (yB B2O) 128000 = true ∧ entOK 2 (yB B2O) 123000 = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

def ok2OK (l : Nat) : Bool := (rowExt l).all (fun g0 => (shiftG 2 (3 - (l : Int))).all (fun g1 =>
  kronOK 10 64 (evZ (ptK (WXof B2O)) (tree2 (sL 1 0 g0 l) (rL g1 l)))))

set_option maxRecDepth 100000 in
theorem ok2OK_1 : ok2OK 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2OK_2 : ok2OK 2 = true := by decide +kernel

theorem ext2O (n0 n1 W : ℝ) (h0 : 1 ≤ n0) (h1 : 1 ≤ n1) (hW : (n0 + 1) * (n1 + 2) + n0 * (n1 + 1) - 1 ≤ W)
    (l : Nat) (hl : l = 1 ∨ l = 2) (g0 : Nat) (hg0 : g0 ∈ rowExt l) (g1 : Nat) (hg1 : g1 ∈ gensOf 2) :
    0 ≤ (mat (letterOf 1 g0) n0 W * Pr l * mat (letterOf 2 g1) n1 W) 0 19 := by
  have hg0' : g0 ∈ gensOf 1 := by
    have h := rowExt_gens
    rcases hl with rfl | rfl
    · simpa using List.all_eq_true.1 h.1 g0 hg0
    · simpa using List.all_eq_true.1 h.2 g0 hg0
  by_cases hs : shOf (letterOf 2 g1) = 3 - (l : ℤ)
  · have hok : ok2OK l = true := by rcases hl with rfl | rfl; exacts [ok2OK_1, ok2OK_2]
    have h := List.all_eq_true.1 (List.all_eq_true.1 hok g0 hg0) g1 (List.mem_filter.2 ⟨hg1, by simp [hs]⟩)
    exact pair_nonneg B2O linB2O 1 g0 g1 l 128000 123000 0 entB2O.1 entB2O.2 hg0' hg1 (by norm_num) h _ _ W h0 h1
      (by simp [B2O, Poly.eval, monoEval]; linarith)
  · rw [gen2_zero 1 (by norm_num) g0 g1 l 0 hg0' hg1 _ _ W (Or.inr hs)]

/-- **Proposition S150, open-start paths of two tiers** -/
theorem open2 (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (hW : ((N 0 : ℝ) + 1) * (N 1 + 2) + N 0 * (N 1 + 1) - 1 ≤ W) (w : ℕ → ℕ) (hv : Valid false 2 w)
    (hc : Connected false 2 w) : 0 ≤ val false 2 N W w := by
  have h0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  have h1 : (1 : ℝ) ≤ N 1 := by exact_mod_cast hN 1
  have hW0 : 2 * (N 0 : ℝ) - 1 ≤ W := by nlinarith
  refine piece2 false N hN W hW0 (by nlinarith) (fun g0 hg0 g1 hg1 l hl => ?_) w hv hc
  have ht : tierType false 2 0 = 1 := by decide
  rw [ht] at hg0 ⊢
  rw [show startSt false = 0 from rfl]
  by_cases hs : shOf (letterOf 1 g0) = (l : ℤ)
  · have hcov : rowCover l = true := by rcases hl with rfl | rfl; exacts [rowCover_ok.1, rowCover_ok.2]
    have h := List.all_eq_true.1 hcov g0 (List.mem_filter.2 ⟨hg0, by simp [hs]⟩)
    rcases Bool.or_eq_true_iff.1 h with he | hc'
    · exact ext2O _ _ W h0 h1 hW l hl g0 (by simpa using he) g1 hg1
    · obtain ⟨c, _, hcc⟩ := List.any_eq_true.1 hc'
      simp only [Bool.and_eq_true, beq_iff_eq] at hcc
      obtain ⟨⟨hcl, hcg⟩, hok⟩ := hcc
      rw [Matrix.mul_assoc, ← hcg]
      refine row_comb_nonneg c hok (N 0) W h0 hW0 _ (fun g hg => ?_)
      rw [← Matrix.mul_assoc]
      have hsup := (Bool.and_eq_true _ _ ▸ hok).1
      have hgx : g ∈ rowExt l := by
        have := List.all_eq_true.1 hsup g hg; rw [hcl] at this; simpa using this
      exact ext2O _ _ W h0 h1 hW l hl g hgx g1 hg1
  · have hlev : levN (0 : Fin 20).val = 0 := by decide
    rw [gen2_zero 1 (by norm_num) g0 g1 l 0 hg0 hg1 _ _ W (by left; rw [hlev]; push_cast; simpa using hs)]

end EL.Short
