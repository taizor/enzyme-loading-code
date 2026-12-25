/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, the level-2 rows after the rise.

  A block (KU or PU) has a lead L ≥ 0, a side entry p (both constant after the rise) and kp = ∓ y; a letter maps
    y ↦ g y + v L - v' p          (g, v, v' the U map of the letter, v the coordinate of the block, v' the other one).
  The invariant `Blk` at the cut t (θ = θ_j Π_{j < u ≤ t} (n_u + 1), |p| ≤ ρ L) is
    global:  y ≤ (X_t - 1 + ε_t) L + θ L - |p|,   -y ≤ (X_t - ε_t) L + θ L - |p|,
    chain:   y ≤ Ap τ t L + Π S + η L - |p|,  -y ≤ Am τ t L + Π S + η L - |p|,   Π = Π_{τ < u ≤ t} (n_u + 1),
  for a stop tier τ ≤ t, 0 ≤ S ≤ q and an error η that fits into the slack of the form of tier τ (`Good`);
  q = the KP lead.  A stop resets S to 0; an entry into the KP row (C1, FC) has S = L ≤ q.
-/
import EnzymeLoadingLean.S135Ineq

set_option Elab.async false

namespace EL.S135
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-! ### the coordinate maps -/

/-- the coordinate pairs (g, v) of the X letters and of the carriers -/
def XP (x g v : ℝ) : Prop := (g = 0 ∧ v = 0) ∨ (g = 0 ∧ v = x) ∨ (g = 0 ∧ v = -x) ∨ (g = x ∧ v = 0) ∨ (g = x ∧ v = x) ∨
  (g = -x ∧ v = 0) ∨ (g = -x ∧ v = -x)
def CP (x g v : ℝ) : Prop := (g = -1 ∧ v = 0) ∨ (g = -1 ∧ v = x) ∨ (g = -1 ∧ v = -x) ∨ (g = x - 1 ∧ v = 0) ∨
  (g = x - 1 ∧ v = x) ∨ (g = -x - 1 ∧ v = 0) ∨ (g = -x - 1 ∧ v = -x)

theorem xMaps_XP (d : LData) (hd : d ∈ xMaps) (x : ℝ) : XP x (gR d x) (vR d x).1 ∧ XP x (gR d x) (vR d x).2 := by
  simp only [xMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [XP, gR, vR]
theorem cMaps_CP (d : LData) (hd : d ∈ cMaps) (x : ℝ) : CP x (gR d x) (vR d x).1 ∧ CP x (gR d x) (vR d x).2 := by
  simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CP, gR, vR] <;> ring_nf <;> simp

theorem XP_abs {x g v : ℝ} (hx : 1 ≤ x) (h : XP x g v) : |v| ≤ x ∧ |g| ≤ x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (constructor <;> rw [abs_le] <;> constructor <;> linarith)
theorem CP_abs {x g v : ℝ} (hx : 1 ≤ x) (h : CP x g v) : |v| ≤ x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [abs_le]; constructor <;> linarith)

/-- the side term: |v' p| ≤ k |p| -/
theorem side (v' p k : ℝ) (h : |v'| ≤ k) : -(k * |p|) ≤ v' * p ∧ v' * p ≤ k * |p| := by
  have : |v' * p| ≤ k * |p| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact abs_le.1 this

section
variable (x X ε L y e : ℝ) (hx : 1 ≤ x) (hX : 1 ≤ X) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) (he : 0 ≤ e)
  (h1 : y ≤ (X - 1 + ε) * L + e) (h2 : -y ≤ (X - ε) * L + e)
include hx hX hε0 hε1 hL he h1 h2

/-- an X map is a stop -/
theorem x_stop (g v : ℝ) (hg : XP x g v) : g * y + v * L ≤ x * (X + ε) * L + x * e ∧
    -(g * y + v * L) ≤ x * (X + ε) * L + x * e := by
  have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ x)
  have a2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x)
  have a3 : 0 ≤ x * (X - 1) * L := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hL
  have a4 : 0 ≤ x * ε * L := mul_nonneg (mul_nonneg (by linarith) hε0) hL
  have a5 : 0 ≤ x * e := mul_nonneg (by linarith) he
  have a6 : 0 ≤ x * L := mul_nonneg (by linarith) hL
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    constructor <;> nlinarith

/-- a carrier is a stop (ratio n - 1) or continues the chains -/
theorem c_chain (g v A B S : ℝ) (hg : CP x g v) (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 0 ≤ S)
    (c1 : y ≤ B * L + S) (c2 : -y ≤ A * L + S) :
    (g = x - 1 ∧ g * y + v * L ≤ x * (X + ε) * L + x * e ∧ -(g * y + v * L) ≤ x * (X + ε) * L + x * e) ∨
    (g * y + v * L ≤ (x + 1) * A * L + (x + 1) * S ∧
      -(g * y + v * L) ≤ ((x + 1) * B + x) * L + (x + 1) * S) := by
  have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ x - 1)
  have a2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x - 1)
  have a3 : 0 ≤ x * (X - 1) * L := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hL
  have a4 : 0 ≤ x * ε * L := mul_nonneg (mul_nonneg (by linarith) hε0) hL
  have a5 : 0 ≤ x * e := mul_nonneg (by linarith) he
  have a6 : 0 ≤ x * L := mul_nonneg (by linarith) hL
  have b1 := mul_le_mul_of_nonneg_left c1 (by linarith : 0 ≤ x)
  have b2 := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ x)
  have b3 : 0 ≤ x * (A - 1) * L := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hL
  have b4 : 0 ≤ x * (B - 1) * L := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hL
  have b5 : 0 ≤ x * S := mul_nonneg (by linarith) hS
  have b6 : 0 ≤ (A - 1) * L := mul_nonneg (by linarith) hL
  have b7 : 0 ≤ (B - 1) * L := mul_nonneg (by linarith) hL
  have b8 : 0 ≤ (X - 1) * L := mul_nonneg (by linarith) hL
  have b9 : 0 ≤ ε * L := mul_nonneg hε0 hL
  have b10 : 0 ≤ (1 - ε) * L := mul_nonneg (by linarith) hL
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; constructor <;> nlinarith
  · right; constructor <;> nlinarith
  · right; constructor <;> nlinarith
  · left; refine ⟨rfl, ?_, ?_⟩ <;> nlinarith
  · left; refine ⟨rfl, ?_, ?_⟩ <;> nlinarith
  · right; constructor <;> nlinarith
  · right; constructor <;> nlinarith

/-- the global bound for a carrier: X' = (n + 1) X + n ε, ε' = 1 - ε (ε = 0 or 1) -/
theorem c_glob (g v : ℝ) (hg : CP x g v) (hε : ε = 0 ∨ ε = 1) :
    g * y + v * L ≤ ((x + 1) * X + x * ε - 1 + (1 - ε)) * L + (x + 1) * e ∧
      -(g * y + v * L) ≤ ((x + 1) * X + x * ε - (1 - ε)) * L + (x + 1) * e := by
  have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ x)
  have a2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x)
  have a3 : 0 ≤ x * (X - 1) * L := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hL
  have a5 : 0 ≤ x * e := mul_nonneg (by linarith) he
  have a6 : 0 ≤ (x - 1) * L := mul_nonneg (by linarith) hL
  have b8 : 0 ≤ (X - 1) * L := mul_nonneg (by linarith) hL
  rcases hε with rfl | rfl <;>
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    constructor <;> nlinarith
end

/-- the stops: an X map, or a carrier of ratio n - 1 -/
theorem stop_core (x X ε L y e : ℝ) (hx : 1 ≤ x) (hX : 1 ≤ X) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) (he : 0 ≤ e)
    (h1 : y ≤ (X - 1 + ε) * L + e) (h2 : -y ≤ (X - ε) * L + e) (g v : ℝ) (hg : XP x g v ∨ (g = x - 1 ∧ CP x g v)) :
    g * y + v * L ≤ x * (X + ε) * L + x * e ∧ -(g * y + v * L) ≤ x * (X + ε) * L + x * e := by
  rcases hg with hg | ⟨rfl, hg⟩
  · exact x_stop x X ε L y _ hx hX hε0 hε1 hL he h1 h2 g v hg
  · have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ x - 1)
    have a2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x - 1)
    have a4 : 0 ≤ x * ε * L := mul_nonneg (mul_nonneg (by linarith) hε0) hL
    have a6 : 0 ≤ (x - 1) * L := mul_nonneg (by linarith) hL
    have b8 : 0 ≤ (X - 1) * L := mul_nonneg (by linarith) hL
    have b9 : 0 ≤ ε * L := mul_nonneg hε0 hL
    have hv : v = 0 ∨ v = x := by
      rcases hg with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; linarith
      · exfalso; linarith
    rcases hv with rfl | rfl <;> constructor <;> nlinarith

/-! ### the invariant of one block -/

/-- an error η at the cut t fits into the slack of the form of tier τ at the cut L - 1 = m + 2 -/
def Good (n : ℕ → ℝ) (m τ t : ℕ) (η : ℝ) : Prop :=
  (n (m + 3) + 1) * (η * prI n (t + 1) (m + 3)) ≤ Bp n τ (m + 2)

/-- the block invariant at the cut t: lead L, side p, y, KP lead q -/
def Blk (n : ℕ → ℝ) (m t : ℕ) (θ ρ L p y q : ℝ) : Prop :=
  0 ≤ L ∧ |p| ≤ ρ * L ∧
    (y ≤ (XT n t - 1 + eps t) * L + (θ * L - |p|) ∧ -y ≤ (XT n t - eps t) * L + (θ * L - |p|)) ∧
    ∃ τ ≤ t, ∃ S η : ℝ, 0 ≤ S ∧ S ≤ q ∧ ρ ≤ η ∧ Good n m τ t η ∧
      y ≤ Ap n τ t * L + (prI n (τ + 1) (t + 1) * S + (η * L - |p|)) ∧
      -y ≤ Am n τ t * L + (prI n (τ + 1) (t + 1) * S + (η * L - |p|))

theorem eps_next (t : ℕ) : eps (t + 1) = 1 - eps t := by
  unfold eps; rcases Nat.even_or_odd t with h | h
  · rw [if_pos h, if_neg (Nat.not_even_iff_odd.2 h.add_one)]; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 h), if_pos h.add_one]; ring
theorem eps_01 (t : ℕ) : eps t = 0 ∨ eps t = 1 := by unfold eps; split_ifs <;> simp
theorem XT_next (n : ℕ → ℝ) (t : ℕ) : XT n (t + 1) = (n (t + 1) + 1) * XT n t + n (t + 1) * eps t := by
  rw [XT_succ]; unfold eps; rcases Nat.even_or_odd t with h | h
  · rw [if_pos h.add_one, if_pos h]; ring
  · rw [if_neg (Nat.not_odd_iff_even.2 h.add_one), if_neg (Nat.not_even_iff_odd.2 h)]; ring

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m t : ℕ) (θ ρ L p y q : ℝ) (hρ0 : 0 ≤ ρ) (hρ : 2 * ρ ≤ θ)
  (hB : Blk n m t θ ρ L p y q)
include hn hρ0 hρ hB

theorem Blk_e : 2 * |p| ≤ θ * L := by
  have := hB.2.1; have := mul_le_mul_of_nonneg_right hρ hB.1; linarith

/-- a stop: an X map of the coordinate, moved by σ ∈ {0, 1} (σ = 1: the letter enters the KP row, L ≤ q') -/
theorem Blk_stop (hgd : Good n m (t + 1) (t + 1) (n (t + 1) * θ + 2 * ρ)) (g v v' σ q' : ℝ)
    (hg : XP (n (t + 1)) g v ∨ (g = n (t + 1) - 1 ∧ CP (n (t + 1)) g v))
    (hσ : σ = 0 ∨ σ = 1) (hv' : |v'| ≤ n (t + 1) + 1) (hq0 : 0 ≤ q') (hq : σ = 0 ∨ L ≤ q') :
    Blk n m (t + 1) ((n (t + 1) + 1) * θ) ρ L p (g * y + (v + σ) * L - v' * p) q' ∧
      -(g * y + (v + σ) * L - v' * p) ≤ (XT n (t + 1) - XT n t - σ) * L + ((n (t + 1) + 1) * θ * L - |p|) := by
  have hp2 := Blk_e n hn m t θ ρ L p y q hρ0 hρ hB
  have hP0 := abs_nonneg p
  obtain ⟨hL, hp, ⟨h1, h2⟩, -⟩ := hB
  have hx := hn (t + 1)
  have hX := (XZ_bounds n hn t).2.2.2.2.2
  have hε := eps_bounds t
  have hθ : 0 ≤ θ := by linarith
  set x := n (t + 1); set X := XT n t
  have hst := stop_core x X (eps t) L y (θ * L - |p|) hx hX hε.1 hε.2 hL (by linarith) h1 h2 g v hg
  obtain ⟨s1, s2⟩ := side v' p _ hv'
  have hσ0 : 0 ≤ σ ∧ σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have eX' := XT_next n t
  have hsL0 : 0 ≤ σ * L := mul_nonneg hσ0.1 hL
  have hpp : (x + 1) * |p| + x * (θ * L - |p|) ≤ (x + 1) * θ * L - |p| := by
    have : (x + 1) * θ * L - |p| - ((x + 1) * |p| + x * (θ * L - |p|)) = θ * L - 2 * |p| := by ring
    linarith
  have hpc : (x + 1) * |p| + x * (θ * L - |p|) ≤ (x * θ + 2 * ρ) * L - |p| := by
    have : (x * θ + 2 * ρ) * L - |p| - ((x + 1) * |p| + x * (θ * L - |p|)) = 2 * (ρ * L - |p|) := by ring
    linarith
  have hX2 : 2 ≤ X := le_trans (XZ_bounds n hn t).1 (XZ_bounds n hn t).2.1
  have eS : sc n (t + 1) = x * (X + eps t) := by rw [sc_stop]; rfl
  have ey : g * y + (v + σ) * L - v' * p = g * y + v * L + σ * L - v' * p := by ring
  have t1 : x * (X + eps t) * L + σ * L ≤ ((x + 1) * X + x * eps t - 1 + (1 - eps t)) * L := by
    have h : ((x + 1) * X + x * eps t - 1 + (1 - eps t)) * L - (x * (X + eps t) * L + σ * L) = (X - eps t - σ) * L := by ring
    have := mul_nonneg (by linarith [hε.2, hσ0.2] : 0 ≤ X - eps t - σ) hL
    linarith
  have t2 : x * (X + eps t) * L ≤ ((x + 1) * X + x * eps t - (1 - eps t)) * L := by
    have h : ((x + 1) * X + x * eps t - (1 - eps t)) * L - x * (X + eps t) * L = (X - 1 + eps t) * L := by ring
    have := mul_nonneg (by linarith [hε.1] : 0 ≤ X - 1 + eps t) hL
    linarith
  have hη : ρ ≤ x * θ + 2 * ρ := by have := mul_nonneg (by linarith : 0 ≤ x) hθ; linarith
  rw [ey]
  refine ⟨⟨hL, hp, ⟨?_, ?_⟩, t + 1, le_rfl, σ * L, x * θ + 2 * ρ, hsL0, ?_, hη, hgd, ?_, ?_⟩, ?_⟩
  · rw [eX', eps_next]; linarith [hst.1]
  · rw [eX', eps_next]; linarith [hst.2]
  · rcases hq with rfl | h
    · rw [zero_mul]; exact hq0
    · have : σ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hσ0.2 hL
      linarith
  · rw [Ap_self, prI_self, one_mul, eS]; linarith [hst.1]
  · rw [Am_self, prI_self, one_mul, eS]; linarith [hst.2]
  · have h : (n (t + 1) * X + X + n (t + 1) * eps t - X - σ) * L = x * (X + eps t) * L - σ * L := by ring
    rw [eX', show (x + 1) * X + x * eps t - X - σ = n (t + 1) * X + X + n (t + 1) * eps t - X - σ by ring, h]
    linarith [hst.2]

/-- a carrier: the chains continue or stop -/
theorem Blk_car (ht : t ≤ m + 1) (hgd : Good n m (t + 1) (t + 1) (n (t + 1) * θ + 2 * ρ)) (g v v' q' : ℝ)
    (hg : CP (n (t + 1)) g v) (hv' : |v'| ≤ n (t + 1)) (hq : q ≤ q') :
    Blk n m (t + 1) ((n (t + 1) + 1) * θ) ρ L p (g * y + v * L - v' * p) q' := by
  have hBB := hB
  have hp2 := Blk_e n hn m t θ ρ L p y q hρ0 hρ hB
  have hP0 := abs_nonneg p
  obtain ⟨hL, hp, ⟨h1, h2⟩, τ, hτ, S, η, hS0, hSq, hη, hG, c1, c2⟩ := hB
  have hx := hn (t + 1)
  have hX := (XZ_bounds n hn t).2.2.2.2.2
  have hε := eps_bounds t
  by_cases hs : g = n (t + 1) - 1
  · have := (Blk_stop n hn m t θ ρ L p y q hρ0 hρ hBB hgd g v v' 0 q' (Or.inr ⟨hs, hg⟩) (Or.inl rfl) (by linarith) (by linarith)
      (Or.inl rfl)).1
    rwa [add_zero] at this
  set x := n (t + 1); set X := XT n t
  have hηL : |p| ≤ η * L := le_trans hp (mul_le_mul_of_nonneg_right hη hL)
  have hPr : 0 ≤ prI n (τ + 1) (t + 1) * S + (η * L - |p|) :=
    add_nonneg (mul_nonneg (le_trans zero_le_one (prI_ge_one n (n0' n hn) _ _)) hS0) (by linarith)
  obtain ⟨g1, g2⟩ := c_glob x X (eps t) L y (θ * L - |p|) hx hX hε.1 hε.2 hL (by linarith) h1 h2 g v hg (eps_01 t)
  obtain ⟨s1, s2⟩ := side v' p _ hv'
  have hpp : x * |p| + (x + 1) * (θ * L - |p|) = (x + 1) * θ * L - |p| := by ring
  have hpe : x * |p| + (x + 1) * (prI n (τ + 1) (t + 1) * S + (η * L - |p|)) =
      prI n (τ + 1) (t + 1) * (x + 1) * S + ((x + 1) * η * L - |p|) := by ring
  rcases c_chain x X (eps t) L y (θ * L - |p|) hx hX hε.1 hε.2 hL (by linarith) h1 h2 g v (Am n τ t) (Ap n τ t) _ hg
      (Am_ge n hn τ t) (Ap_ge n hn τ t) hPr c1 c2 with ⟨h, -⟩ | ⟨r1, r2⟩
  · exact absurd h hs
  refine ⟨hL, hp, ⟨?_, ?_⟩, τ, by omega, S, (x + 1) * η, hS0, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [XT_next, eps_next]; linarith
  · rw [XT_next, eps_next]; linarith
  · have := mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ η); linarith
  · unfold Good at hG ⊢
    rw [prI_split' n (t + 1) (t + 1 + 1) (m + 3) (by omega) (by omega), prI_succ n _ _ le_rfl, prI_self] at hG
    refine le_trans (le_of_eq ?_) hG; ring
  · rw [Ap_succ n τ t hτ, prI_succ n _ _ (by omega : τ + 1 ≤ t + 1)]; linarith
  · rw [Am_succ n τ t hτ, prI_succ n _ _ (by omega : τ + 1 ≤ t + 1)]; linarith

end

/-! ### the rows after the rise -/

/-- the level-2 row at the cut j + |ws|, from the row π₀ at the cut j (letters from the last tier back) -/
noncomputable def post (n : ℕ → ℝ) (W : ℝ) (j : ℕ) (π0 : ℕ → ℝ) : List Ent → ℕ → ℝ
  | [] => π0
  | M :: ws => fun y => if lev2 y then nxt2 (ev M (n (j + ws.length + 1)) W) (post n W j π0 ws) y else 0

/-- the invariant of a level-2 row at the cut t -/
def Inv2 (n : ℕ → ℝ) (m t : ℕ) (θ ρ : ℝ) (π : ℕ → ℝ) : Prop :=
  KPI π ∧ Blk n m t θ ρ (π 10) (π 11) (-π 12) (π 18) ∧ Blk n m t θ ρ (π 14) (π 13) (π 15) (π 18)

theorem Blk_zero (n : ℕ → ℝ) (m t : ℕ) (θ ρ : ℝ) (hgd : Good n m t t ρ) : Blk n m t θ ρ 0 0 0 0 := by
  refine ⟨le_rfl, by simp, by simp, t, le_rfl, 0, ρ, le_rfl, le_rfl, le_rfl, hgd, by simp, by simp⟩

theorem Inv2_zero (n : ℕ → ℝ) (m t : ℕ) (θ ρ : ℝ) (hgd : Good n m t t ρ) (π : ℕ → ℝ) (h : ∀ y, lev2 y = true → π y = 0) :
    Inv2 n m t θ ρ π := by
  unfold Inv2 KPI
  rw [h 10 rfl, h 11 rfl, h 12 rfl, h 13 rfl, h 14 rfl, h 15 rfl, h 16 rfl, h 17 rfl, h 18 rfl]
  have := Blk_zero n m t θ ρ hgd
  simp only [neg_zero]; exact ⟨⟨by simp, by simp⟩, this, this⟩

set_option maxHeartbeats 1000000 in
/-- **one letter keeps the invariant** (W + 1 ≥ X_{t+1} + θ_{t+1}, W ≥ 3 n) -/
theorem Inv2_step (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m t : ℕ) (θ ρ W : ℝ) (hρ0 : 0 ≤ ρ) (hρ : 2 * ρ ≤ θ) (ht : t ≤ m + 1)
    (hgd : Good n m (t + 1) (t + 1) (n (t + 1) * θ + 2 * ρ)) (π : ℕ → ℝ) (h : Inv2 n m t θ ρ π) (M : Ent)
    (hM : M ∈ TierDB.midL) (h3 : 3 * n (t + 1) ≤ W) (hW : XT n (t + 1) + (n (t + 1) + 1) * θ ≤ W + 1) :
    Inv2 n m (t + 1) ((n (t + 1) + 1) * θ) ρ (fun y => if lev2 y then nxt2 (ev M (n (t + 1)) W) π y else 0) := by
  obtain ⟨i, hi, rfl⟩ := mem_getD _ M hM
  rw [midL_len] at hi
  have hm := List.all_eq_true.1 mid2_all i (List.mem_range.2 hi)
  simp only [mid2OK1] at hm
  set x := n (t + 1) with hxd
  cases hq : midHint.lookup i with
  | none =>
    rw [hq] at hm
    refine Inv2_zero n m _ _ _ (by
      unfold Good at hgd ⊢
      have h1 := hn (t + 1); have h2 := prI_ge_one n (n0' n hn) (t + 1 + 1) (m + 3); have h3 := hn (m + 3)
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) (by linarith)) hgd
      have := mul_nonneg (by linarith : 0 ≤ n (t + 1)) (by linarith : 0 ≤ θ); linarith) _ (fun y hy => ?_)
    simp only [hy, if_true]
    have hz : ∀ s, lev2 s = true → ev (TierDB.midL.getD i []) x W s y = 0 := fun s hs => ev_zero_lev22 _ hm x W s y hs hy
    unfold nxt2; simp only [sum9']
    rw [hz 10 rfl, hz 11 rfl, hz 12 rfl, hz 13 rfl, hz 14 rfl, hz 15 rfl, hz 16 rfl, hz 17 rfl, hz 18 rfl]; ring
  | some q =>
    rw [hq] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hs, -⟩, hb⟩ := hm
    set d := dOf q.1
    set π' : ℕ → ℝ := fun y => if lev2 y then nxt2 (ev (TierDB.midL.getD i []) x W) π y else 0 with hπ'
    have hP : ∀ y, lev2 y = true → π' y = nxt2 (E2mat d q.2 x W) π y := fun y hy => by
      simp only [hπ', hy, if_true]
      exact nxt2_congr _ _ _ y (fun x' hx' => lookup2_sound _ _ hb x W x' y (mem_pairs2 x' y hx' hy))
    obtain ⟨hK, hKU, hPU⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := nxt2_U d q.2 x W π
    rw [← hP 10 rfl] at b1; rw [← hP 11 rfl] at b2; rw [← hP 12 rfl] at b3
    rw [← hP 13 rfl] at b4; rw [← hP 14 rfl] at b5; rw [← hP 15 rfl] at b6
    obtain ⟨k0, k1, k2, k3⟩ := nxt2_KP d q.2 x W π
    rw [← hP 16 rfl, ← hP 17 rfl, ← hP 18 rfl] at k0 k1 k2 k3
    have hX3 := hint_X i hi q.1 q.2 (by rw [hq])
    have hS3 := hint_S i hi q.1 q.2 (by rw [hq])
    have hx1 : 1 ≤ x := hn _
    have hX1 := (XZ_bounds n hn t).2.2.2.2.2
    have eK : -π' 12 = gR d x * (-π 12) + (vR d x).2 * π 10 - (vR d x).1 * π 11 := by rw [b3]; ring
    have eP : π' 15 = gR d x * π 15 + (vR d x).1 * π 14 - (vR d x).2 * π 13 := by rw [b6]; ring
    have hpK : |π 11| ≤ |π 11| := le_rfl
    have q0 : 0 ≤ π 18 := le_trans (abs_nonneg _) hK.1
    rcases (show q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2 ∨ q.2 = 3 by omega) with h | h | h | h
    · -- a carrier
      obtain ⟨e16, e17, e18⟩ := k0 h
      have hgrow := carrier_grow d (hX3.2 h) x W hx1 h3 π π' e18 hK
      obtain ⟨c1, c2⟩ := cMaps_CP d (hX3.2 h) x
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e16, abs_neg]; linarith [hK.1]
      · rw [e17, abs_neg]; linarith [hK.2]
      · rw [b1, b2, eK]; exact Blk_car n hn m t θ ρ _ _ _ _ hρ0 hρ hKU ht hgd _ _ _ _ c2 (CP_abs hx1 c1) hgrow
      · rw [b4, b5, eP]; exact Blk_car n hn m t θ ρ _ _ _ _ hρ0 hρ hPU ht hgd _ _ _ _ c1 (CP_abs hx1 c2) hgrow
    · -- C1: a stop, the PU coordinate moved by 1, the KP row = the PU row
      obtain ⟨e16, e17, e18⟩ := k1 h
      obtain ⟨ev, eg⟩ := subA_v d x
      obtain ⟨c1, c2⟩ := xMaps_XP _ (hS3.1 h) x
      have ev1 : (vR d x).1 = (vR (subA d) x).1 + 1 := by rw [ev]
      have ev2 : (vR d x).2 = (vR (subA d) x).2 := by rw [ev]
      have a1 := (XP_abs hx1 c1).1; have a2 := (XP_abs hx1 c2).1
      have a1' : |(vR d x).1| ≤ x + 1 := by
        rw [ev1]; have := abs_add_le (vR (subA d) x).1 1; rw [abs_one] at this; linarith
      have hL := hPU.1
      have low := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hPU hgd (gR d x) (vR (subA d) x).1 (vR d x).2 1 (max (π 14) 0) (Or.inl (by rw [eg]; exact c1))
        (Or.inr rfl) (by rw [ev2]; linarith) (le_max_right _ _) (Or.inr (le_max_left _ _))).2
      rw [← ev1, ← eP] at low
      have e18' : π' 18 = W * π 14 + π' 15 := by rw [e18, b6]; ring
      have h13 := Blk_e n hn m t θ ρ _ _ _ _ hρ0 hρ hPU
      have hXm : 0 ≤ (XT n t - 1) * π 14 := mul_nonneg (by linarith) hL
      have hW' := mul_le_mul_of_nonneg_right hW hL
      have hq1 : π 14 + |π 13| ≤ π' 18 := by rw [e18']; nlinarith
      have hq0 : 0 ≤ π' 18 := by linarith [abs_nonneg (π 13)]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e16]; linarith
      · rw [e17, abs_of_nonneg hL]; linarith [abs_nonneg (π 13)]
      · rw [b1, b2, eK]
        have := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hKU hgd (gR d x) (vR d x).2 (vR d x).1 0 (π' 18) (Or.inl (by rw [eg, ev2]; exact c2))
          (Or.inl rfl) a1' hq0 (Or.inl rfl)).1
        rwa [add_zero] at this
      · rw [b4, b5, eP]
        have := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hPU hgd (gR d x) (vR (subA d) x).1 (vR d x).2 1 (π' 18) (Or.inl (by rw [eg]; exact c1))
          (Or.inr rfl) (by rw [ev2]; linarith) hq0 (Or.inr (by linarith [abs_nonneg (π 13)]))).1
        rwa [← ev1] at this
    · -- FC: a stop, the KU coordinate moved by 1, the KP row = - the KU row
      obtain ⟨e16, e17, e18⟩ := k2 h
      obtain ⟨ev, eg⟩ := subB_v d x
      obtain ⟨c1, c2⟩ := xMaps_XP _ (hS3.2 h) x
      have ev1 : (vR d x).1 = (vR (subB d) x).1 := by rw [ev]
      have ev2 : (vR d x).2 = (vR (subB d) x).2 + 1 := by rw [ev]
      have a1 := (XP_abs hx1 c1).1; have a2 := (XP_abs hx1 c2).1
      have a2' : |(vR d x).2| ≤ x + 1 := by
        rw [ev2]; have := abs_add_le (vR (subB d) x).2 1; rw [abs_one] at this; linarith
      have hL := hKU.1
      have low := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hKU hgd (gR d x) (vR (subB d) x).2 (vR d x).1 1 (max (π 10) 0) (Or.inl (by rw [eg]; exact c2))
        (Or.inr rfl) (by rw [ev1]; linarith) (le_max_right _ _) (Or.inr (le_max_left _ _))).2
      rw [← ev2, ← eK] at low
      have e18' : π' 18 = W * π 10 - π' 12 := by rw [e18, b3]; ring
      have h11 := Blk_e n hn m t θ ρ _ _ _ _ hρ0 hρ hKU
      have hXm : 0 ≤ (XT n t - 1) * π 10 := mul_nonneg (by linarith) hL
      have hW' := mul_le_mul_of_nonneg_right hW hL
      have hq1 : π 10 + |π 11| ≤ π' 18 := by rw [e18']; nlinarith
      have hq0 : 0 ≤ π' 18 := by linarith [abs_nonneg (π 11)]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e16, abs_neg, abs_of_nonneg hL]; linarith [abs_nonneg (π 11)]
      · rw [e17, abs_neg]; linarith
      · rw [b1, b2, eK]
        have := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hKU hgd (gR d x) (vR (subB d) x).2 (vR d x).1 1 (π' 18) (Or.inl (by rw [eg]; exact c2))
          (Or.inr rfl) (by rw [ev1]; linarith) hq0 (Or.inr (by linarith [abs_nonneg (π 11)]))).1
        rwa [← ev2] at this
      · rw [b4, b5, eP]
        have := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hPU hgd (gR d x) (vR d x).1 (vR d x).2 0 (π' 18) (Or.inl (by rw [eg, ev1]; exact c1))
          (Or.inl rfl) a2' hq0 (Or.inl rfl)).1
        rwa [add_zero] at this
    · -- an X or uT letter: a stop, the KP row vanishes
      obtain ⟨e16, e17, e18⟩ := k3 (by omega)
      obtain ⟨c1, c2⟩ := xMaps_XP d (hX3.1 h) x
      have a1 := (XP_abs hx1 c1).1; have a2 := (XP_abs hx1 c2).1
      refine ⟨⟨by rw [e16, e18]; simp, by rw [e17, e18]; simp⟩, ?_, ?_⟩
      · rw [b1, b2, eK, e18]
        have := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hKU hgd (gR d x) (vR d x).2 (vR d x).1 0 0 (Or.inl c2) (Or.inl rfl) (by linarith)
          le_rfl (Or.inl rfl)).1
        rwa [add_zero] at this
      · rw [b4, b5, eP, e18]
        have := (Blk_stop n hn m t θ ρ _ _ _ _ hρ0 hρ hPU hgd (gR d x) (vR d x).1 (vR d x).2 0 0 (Or.inl c1) (Or.inl rfl) (by linarith)
          le_rfl (Or.inl rfl)).1
        rwa [add_zero] at this

end EL.S135
