/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, the last letters.

  At the cut L - 1 the invariant `Inv2` gives for each block, with z = W + 1 and c = n_L,
    (a) c (y + L + |p|) + L ≤ z L,   (b) c (-y + |p|) + L ≤ z L,   (d) |p| ≤ L,   (e) (c + 1)(-y + |p|) ≤ z L + W q
  (`Fin4`).  Each of the 271 last letters is ≥ 0 on these cones (`last2_all`, one kernel check): a block with a
  coefficient |g| ≤ c of y uses (a), (b), (d); a coefficient c + 1 uses (e), and then the KP part is ≥ W q.
-/
import EnzymeLoadingLean.S135Lev2

set_option Elab.async false

namespace EL.S135
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-- the four facts of a block at the cut L - 1 -/
def Fin4 (c W L p y q : ℝ) : Prop :=
  0 ≤ L ∧ c * (y + L + |p|) + L ≤ (W + 1) * L ∧ c * (-y + |p|) + L ≤ (W + 1) * L ∧ |p| ≤ L ∧
    (c + 1) * (-y + |p|) ≤ (W + 1) * L + W * q

theorem fin4 (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (θ ρ L p y q : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : 2 * ρ ≤ θ) (hρ1 : ρ ≤ 1) (hθ : n (m + 3) * (XT n (m + 2) + eps (m + 2) + θ) + 1 ≤ W + 1)
    (hB : Blk n m (m + 2) θ ρ L p y q) : Fin4 (n (m + 3)) W L p y q := by
  have hp2 := Blk_e n hn m _ θ ρ L p y q hρ0 hρ hB
  have hP0 := abs_nonneg p
  obtain ⟨hL, hp, ⟨h1, h2⟩, τ, hτ, S, η, hS0, hSq, hη, hG, c1, c2⟩ := hB
  have hc := hn (m + 3)
  have hc0 : 0 ≤ n (m + 3) := by linarith
  have hεL : 0 ≤ eps (m + 2) * L := mul_nonneg (eps_bounds (m + 2)).1 hL
  have hθL := mul_le_mul_of_nonneg_right hθ hL
  have key : ∀ v, v ≤ (XT n (m + 2) + eps (m + 2) + θ) * L → n (m + 3) * v + L ≤ (W + 1) * L := fun v hv => by
    have := mul_le_mul_of_nonneg_left hv hc0; linarith
  refine ⟨hL, key _ (by linarith), key _ (by linarith), le_trans hp ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hρ1 hL; linarith
  · unfold Good at hG
    rw [show m + 2 + 1 = m + 3 from rfl, prI_self, mul_one] at hG
    have hAB := W_AB n hn m W hW τ hτ
    have hPi := W_ge_Pi n hn m W hW τ hτ
    have hW0 := W_nonneg' n hn m W hW
    have e1 := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ n (m + 3) + 1)
    have e2 := mul_le_mul_of_nonneg_right hAB hL
    have e3 := mul_le_mul_of_nonneg_right hG hL
    have e4 := mul_le_mul_of_nonneg_right hPi hS0
    have e5 := mul_le_mul_of_nonneg_left hSq hW0
    rw [show m + 2 + 1 = m + 3 from rfl] at e1
    linarith

/-! ### the check of a last letter -/

def cE' : KE := .fac 3 [(1, [0, 0, 1])]
def zE' : KE := .add (.fac 3 yW) (cE 1)
def wE' : KE := .fac 3 yW

/-- a block functional α L + β p + g y with |g| ≤ c -/
def bD (α β g : KE) : Bool := chkA g && [cE 0, subE β g, subE (negE β) g].all (fun δ =>
  chkA (subE (subE (.mul cE' α) (.mul g wE')) (.mul δ cE')))
def bU (α β g : KE) : Bool := chkA (negE g) && [cE 0, .add β g, .add (negE β) g].all (fun δ =>
  chkA (subE (.add (.mul cE' α) (.mul g (subE wE' cE'))) (.mul δ cE')))
/-- the coefficient of y is c + 1 -/
def bS (α β g : KE) : Bool := zeroC (subE g c1E) && chkA (subE α zE') && chkA (subE g β) && chkA (.add g β)

def kp0 (k : Nat) : Bool :=
  chkA (.add (gT k 18) (.add (negE (gT k 16)) (negE (gT k 17)))) && chkA (.add (gT k 18) (.add (gT k 16) (negE (gT k 17)))) &&
  chkA (.add (gT k 18) (.add (negE (gT k 16)) (gT k 17))) && chkA (.add (gT k 18) (.add (gT k 16) (gT k 17)))

def kuB (k : Nat) (f : KE → KE → KE → Bool) : Bool := f (gT k 10) (gT k 11) (negE (gT k 12))
def puB (k : Nat) (f : KE → KE → KE → Bool) : Bool := f (gT k 14) (gT k 13) (gT k 15)
def bG (α β g : KE) : Bool := bD α β g || bU α β g

def lastE (k : Nat) : Bool :=
  (kp0 k && kuB k bG && puB k bG) || (kpWOK k && ((kuB k bS && puB k bG) || (kuB k bG && puB k bS)))

set_option maxRecDepth 100000 in
theorem last2_all : (List.range 271).all lastE = true := by decide +kernel

/-! ### soundness -/

section
variable (a c W : ℝ) (hD : Dom a 1 c W)

theorem evR_cE'' : evR (yv a 1 c W) cE' = c := by simp [cE', evR, yv3, Poly.eval, monoEval, v3]
theorem evR_wE' : evR (yv a 1 c W) wE' = W := by simp [wE', yW, evR, yv3, Poly.eval, monoEval, v3]
theorem evR_zE' : evR (yv a 1 c W) zE' = W + 1 := by
  have h := evR_wE' a c W; simp only [wE', evR] at h; simp only [zE', evR]; rw [h, evR_cE]; norm_num

/-- the largest of 0, β - g, -β - g, against |p| ≤ L -/
theorem max3 (L p β g T : ℝ) (hp : |p| ≤ L) (hg : 0 ≤ g) (h0 : 0 ≤ T) (h1 : (β - g) * L ≤ T) (h2 : (-β - g) * L ≤ T) :
    |β| * |p| - g * |p| ≤ T := by
  have hP := abs_nonneg p
  rcases le_total (|β|) g with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h hP]
  · have e1 : (|β| - g) * |p| ≤ (|β| - g) * L := mul_le_mul_of_nonneg_left hp (by linarith)
    rcases abs_cases β with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at e1 ⊢ <;> linarith

include hD

theorem bD_sound (α β g : KE) (h : bD α β g = true) (L p y q : ℝ) (hF : Fin4 c W L p y q) :
    0 ≤ evR (yv a 1 c W) α * L + evR (yv a 1 c W) β * p + evR (yv a 1 c W) g * y := by
  obtain ⟨hL, -, hb, hp, -⟩ := hF
  have hc : 0 < c := by linarith [hD.2.2.1]
  simp only [bD, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have E := fun e (h : chkA e = true) => chkA_sound e h a 1 c W hD
  have g0 := E _ h0; have g1 := E _ h1; have g2 := E _ h2; have g3 := E _ h3
  simp only [evR_subE, evR_negE', evR, evR_cE'', evR_wE', evR_cE] at g1 g2 g3
  set A := evR (yv a 1 c W) α; set B := evR (yv a 1 c W) β; set G := evR (yv a 1 c W) g
  push_cast at g1
  have m3 := max3 (c * L) (c * p) B G ((c * A - G * W) * L) (by rw [abs_mul, abs_of_pos hc]; nlinarith) g0
    (by nlinarith [mul_nonneg (by linarith : 0 ≤ c * A - G * W) hL]) (by nlinarith [mul_nonneg g2 hL])
    (by nlinarith [mul_nonneg g3 hL])
  rw [abs_mul, abs_of_pos hc] at m3
  have k1 := mul_le_mul_of_nonneg_left hb g0
  have k2 : -(|B| * |p|) ≤ B * p := by rw [← abs_mul]; exact neg_abs_le _
  have k3 := mul_le_mul_of_nonneg_left k2 hc.le
  have : 0 ≤ c * (A * L + B * p + G * y) := by nlinarith
  exact (mul_nonneg_iff_of_pos_left hc).1 this

theorem bU_sound (α β g : KE) (h : bU α β g = true) (L p y q : ℝ) (hF : Fin4 c W L p y q) :
    0 ≤ evR (yv a 1 c W) α * L + evR (yv a 1 c W) β * p + evR (yv a 1 c W) g * y := by
  obtain ⟨hL, hb, -, hp, -⟩ := hF
  have hc : 0 < c := by linarith [hD.2.2.1]
  simp only [bU, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have E := fun e (h : chkA e = true) => chkA_sound e h a 1 c W hD
  have g0 := E _ h0; have g1 := E _ h1; have g2 := E _ h2; have g3 := E _ h3
  simp only [evR_subE, evR_negE', evR, evR_cE'', evR_wE', evR_cE] at g0 g1 g2 g3
  set A := evR (yv a 1 c W) α; set B := evR (yv a 1 c W) β; set G := evR (yv a 1 c W) g
  push_cast at g1
  have m3 := max3 (c * L) (c * p) B (-G) ((c * A + G * (W - c)) * L) (by rw [abs_mul, abs_of_pos hc]; nlinarith) g0
    (by nlinarith [mul_nonneg (by linarith : 0 ≤ c * A + G * (W - c)) hL]) (by nlinarith [mul_nonneg g2 hL])
    (by nlinarith [mul_nonneg g3 hL])
  rw [abs_mul, abs_of_pos hc] at m3
  have k1 := mul_le_mul_of_nonneg_left hb g0
  have k2 : -(|B| * |p|) ≤ B * p := by rw [← abs_mul]; exact neg_abs_le _
  have k3 := mul_le_mul_of_nonneg_left k2 hc.le
  have : 0 ≤ c * (A * L + B * p + G * y) := by nlinarith
  exact (mul_nonneg_iff_of_pos_left hc).1 this

theorem bS_sound (α β g : KE) (h : bS α β g = true) (L p y q : ℝ) (hF : Fin4 c W L p y q) :
    0 ≤ evR (yv a 1 c W) α * L + evR (yv a 1 c W) β * p + evR (yv a 1 c W) g * y + W * q := by
  obtain ⟨hL, -, -, hp, hb⟩ := hF
  simp only [bS, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have E := fun e (h : chkA e = true) => chkA_sound e h a 1 c W hD
  have g0 := zeroC_sound a c W _ h0 hD
  have g1 := E _ h1; have g2 := E _ h2; have g3 := E _ h3
  rw [evR_subE, evR_c1E] at g0
  simp only [evR_subE, evR, evR_zE'] at g1 g2 g3
  set A := evR (yv a 1 c W) α; set B := evR (yv a 1 c W) β; set G := evR (yv a 1 c W) g
  have e : G = c + 1 := by linarith
  rw [e] at g2 g3 ⊢
  have k1 := mul_nonneg g1 hL
  have k2 : -(|B| * |p|) ≤ B * p := by rw [← abs_mul]; exact neg_abs_le _
  have k3 : |B| * |p| ≤ (c + 1) * |p| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  nlinarith

theorem bG_sound (α β g : KE) (h : bG α β g = true) (L p y q : ℝ) (hF : Fin4 c W L p y q) :
    0 ≤ evR (yv a 1 c W) α * L + evR (yv a 1 c W) β * p + evR (yv a 1 c W) g * y := by
  simp only [bG, Bool.or_eq_true] at h
  rcases h with h | h
  · exact bD_sound a c W hD α β g h L p y q hF
  · exact bU_sound a c W hD α β g h L p y q hF

/-- **a last letter is ≥ 0 on the invariant** -/
theorem last2_sound (k : Nat) (hk : k < 271) (π : ℕ → ℝ) (hK : KPI π)
    (h1 : Fin4 c W (π 10) (π 11) (-π 12) (π 18)) (h2 : Fin4 c W (π 14) (π 13) (π 15) (π 18)) :
    0 ≤ ∑ x ∈ Ico 10 19, π x * ev (TierDB.lastL.getD k []) c W x 19 := by
  have h := List.all_eq_true.1 last2_all k (List.mem_range.2 hk)
  have q0 : 0 ≤ π 18 := le_trans (abs_nonneg _) hK.1
  have hS : ∑ x ∈ Ico 10 19, π x * ev (TierDB.lastL.getD k []) c W x 19 =
      π 10 * ev (TierDB.lastL.getD k []) c W 10 19 + π 11 * ev (TierDB.lastL.getD k []) c W 11 19 +
      π 12 * ev (TierDB.lastL.getD k []) c W 12 19 + π 13 * ev (TierDB.lastL.getD k []) c W 13 19 +
      π 14 * ev (TierDB.lastL.getD k []) c W 14 19 + π 15 * ev (TierDB.lastL.getD k []) c W 15 19 +
      π 16 * ev (TierDB.lastL.getD k []) c W 16 19 + π 17 * ev (TierDB.lastL.getD k []) c W 17 19 +
      π 18 * ev (TierDB.lastL.getD k []) c W 18 19 := by
    simp only [Finset.sum_Ico_succ_top (by omega : 10 ≤ 18), Finset.sum_Ico_succ_top (by omega : 10 ≤ 17),
      Finset.sum_Ico_succ_top (by omega : 10 ≤ 16), Finset.sum_Ico_succ_top (by omega : 10 ≤ 15),
      Finset.sum_Ico_succ_top (by omega : 10 ≤ 14), Finset.sum_Ico_succ_top (by omega : 10 ≤ 13),
      Finset.sum_Ico_succ_top (by omega : 10 ≤ 12), Finset.sum_Ico_succ_top (by omega : 10 ≤ 11),
      Finset.sum_Ico_succ_top (by omega : 10 ≤ 10), Finset.Ico_self, Finset.sum_empty, zero_add]
  rw [hS]
  have G : ∀ x, evR (yv a 1 c W) (gT k x) = ev (TierDB.lastL.getD k []) c W x 19 := fun x => evR_gT a 1 c W k x
  simp only [lastE, kuB, puB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hkp, hu⟩, hp⟩ | ⟨hkp, h⟩
  · have e1 := bG_sound a c W hD _ _ _ hu _ _ _ _ h1
    have e2 := bG_sound a c W hD _ _ _ hp _ _ _ _ h2
    rw [evR_negE', G, G, G] at e1; rw [G, G, G] at e2
    have e3 := kp_term π hK (ev (TierDB.lastL.getD k []) c W 16 19) (ev (TierDB.lastL.getD k []) c W 17 19)
      (ev (TierDB.lastL.getD k []) c W 18 19) (by
        simp only [kp0, Bool.and_eq_true] at hkp
        obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hkp
        have E := fun e (h : chkA e = true) => chkA_sound e h a 1 c W hD
        have f1 := E _ f1; have f2 := E _ f2; have f3 := E _ f3; have f4 := E _ f4
        simp only [evR, evR_negE', G] at f1 f2 f3 f4
        rcases abs_cases (ev (TierDB.lastL.getD k []) c W 16 19) with ⟨a1, -⟩ | ⟨a1, -⟩ <;>
          rcases abs_cases (ev (TierDB.lastL.getD k []) c W 17 19) with ⟨a2, -⟩ | ⟨a2, -⟩ <;>
          rw [a1, a2] <;> linarith)
    linarith
  · have e3 := kp_W π (fun x => ev (TierDB.lastL.getD k []) c W x 19) W hK (kpW_sound k hkp a c W hD)
    beta_reduce at e3
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have e1 := bS_sound a c W hD _ _ _ hu _ _ _ _ h1
      have e2 := bG_sound a c W hD _ _ _ hp _ _ _ _ h2
      rw [evR_negE', G, G, G] at e1; rw [G, G, G] at e2
      linarith
    · have e1 := bG_sound a c W hD _ _ _ hu _ _ _ _ h1
      have e2 := bS_sound a c W hD _ _ _ hp _ _ _ _ h2
      rw [evR_negE', G, G, G] at e1; rw [G, G, G] at e2
      linarith

end

end EL.S135
