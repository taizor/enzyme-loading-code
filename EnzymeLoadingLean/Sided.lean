/-
  Phase 05 (C, D): consequences of the concrete Lemma S64 on an actual path.
  * PREM-SIDED (`prem_sided`): h_t ≤ F_t with F_t the sided bound of lib/c1.Region.bounds (X_t, Z_t of EL.Path).
  * axis bounds (`axis_bound`), DIAG for every t (`diag`): h_t(±(1,1)) ≤ Π_t - 1.
  * the mixed-sign recurrences (`mixed_rec`), their initial values (`mixed_init`) and the larger-side equality of the
    Lemma S68 claim (`S68_sided`): at u = (x, -z), x ≥ z ≥ 0, p_t = X_t x + Z_t z (even t), q_t = X_t x + Z_t z (odd t).
  * mirror symmetry of every reachable set (`Ht_mirror`).
-/
import EnzymeLoadingLean.S64
import EnzymeLoadingLean.BothParities

namespace EL.S64
open EL.Support EL.Cones EL.Letters EL.Path Finset

/-! ### the sided bound F_t -/

/-- the sided bound at an even cut (larger side: the positive component / the positive sign) -/
noncomputable def FsE (X Z : ℝ) (u : Row) : ℝ :=
  if 0 ≤ u.1 then
    (if u.2 ≤ 0 then (if -u.2 ≤ u.1 then X * u.1 + Z * (-u.2) else (X - 1) * (-u.2) + (Z + 1) * u.1)
     else X * max u.1 u.2)
  else
    (if 0 ≤ u.2 then (if -u.1 ≤ u.2 then X * u.2 + Z * (-u.1) else (X - 1) * (-u.1) + (Z + 1) * u.2)
     else (X - 1) * max (-u.1) (-u.2))

/-- the sided bound at the cut t: F_t(u) = FsE(u) for even t, FsE(-u) for odd t (the larger side is exchanged) -/
noncomputable def Fs (par : Bool) (X Z : ℝ) (u : Row) : ℝ := if par then FsE X Z (-u) else FsE X Z u

/-- closes a branch of a cone computation; a branch whose conditions force α = 0 or β = 0 is closed after the
substitution -/
macro "cone_close" a:ident b:ident : tactic => `(tactic| first
  | (ring_nf at * <;> linarith)
  | (have h0 : $a = 0 := by linarith
     subst h0; ring_nf at * <;> linarith)
  | (have h0 : $b = 0 := by linarith
     subst h0; ring_nf at * <;> linarith)
  | (have h0 : $a = 0 := by linarith
     have h1 : $b = 0 := by linarith
     subst h0 h1; ring_nf at * <;> linarith))

theorem FsE_coneLin (X Z : ℝ) : ConeLin (FsE X Z) := by
  intro k α β ha hb
  fin_cases k <;> simp only [comb, ray, rayZ, FsE] <;> norm_num <;> (try simp only [max_def]) <;> split_ifs <;>
    cone_close α β

theorem Fs_coneLin (par : Bool) (X Z : ℝ) : ConeLin (Fs par X Z) := by
  cases par <;> intro k α β ha hb <;> simp only [Fs, Bool.false_eq_true, if_false, if_true]
  · exact FsE_coneLin X Z k α β ha hb
  · exact (FsE_coneLin X Z).comp_neg k α β ha hb

/-! ### invariants of X_t, Z_t -/

theorem XZ_inv (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, 1 ≤ ZT n t ∧ 1 ≤ XT n t - ZT n t
  | 0 => by obtain ⟨-, hX, hZ⟩ := XZ_init n; rw [hX, hZ]; constructor <;> linarith [hn 0]
  | t + 1 => by
    obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
    rw [XT_succ, ZT_succ]
    have := hn (t + 1)
    by_cases h : Odd (t + 1)
    · have h' : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 h
      simp only [h, h', ite_true, ite_false]; constructor <;> nlinarith
    · have h' : Even (t + 1) := Nat.not_odd_iff_even.1 h
      simp only [h, h', ite_true, ite_false]; constructor <;> nlinarith

/-! ### PREM-SIDED -/

theorem prem_sided_base (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (u : Row) :
    hT n 0 u ≤ Fs false (n 0 + 1) (n 0) u := by
  have hN := hn 0
  apply h_le; intro p hp
  rw [ip_comm]
  refine ray_reduce (fun u => ip p u) _ (ip_coneLin p) (Fs_coneLin false _ _) (fun i => ?_) u
  simp only [Ht, H0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> simp only [Fs, FsE, ray, rayZ, ip] <;> norm_num <;> linarith

theorem prem_sided_step (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (par : Bool) (X Z x : ℝ) (hx : 1 ≤ x)
    (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z) (X' Z' : ℝ) (hX' : X' = (x + 1) * X + (if par then x else 0))
    (hZ' : Z' = (x + 1) * Z + (if par then 0 else x)) :
    (∀ u, x * Fs (!par) X Z u + c1t x u ≤ Fs par X' Z' u) ∧
      (∀ u, (x + 1) * Fs (!par) X Z (-u) - x * mn u ≤ Fs par X' Z' u) := by
  have hx0 : (0 : ℝ) ≤ x - 1 := by linarith
  have hz0 : (0 : ℝ) ≤ Z - 1 := by linarith
  have hd0 : (0 : ℝ) ≤ X - Z - 1 := by linarith
  constructor
  · intro u
    refine ray_reduce _ _ (((Fs_coneLin _ X Z).smul x).add (c1t_coneLin x hx)) (Fs_coneLin par X' Z') (fun i => ?_) u
    subst hX' hZ'
    cases par <;> fin_cases i <;> simp only [Fs, FsE, ray, rayZ, c1t, Bool.not_false, Bool.not_true] <;> norm_num <;>
      (try simp only [max_def]) <;> (try split_ifs) <;> nlinarith [mul_nonneg hx0 hz0, mul_nonneg hx0 hd0]
  · intro u
    refine ray_reduce _ _ ((((Fs_coneLin _ X Z).comp_neg).smul (x + 1)).sub (mn_coneLin.smul x))
      (Fs_coneLin par X' Z') (fun i => ?_) u
    subst hX' hZ'
    cases par <;> fin_cases i <;> simp only [Fs, FsE, ray, rayZ, mn, Bool.not_false, Bool.not_true] <;> norm_num <;>
      (try simp only [max_def]) <;> (try split_ifs) <;> nlinarith [mul_nonneg hx0 hz0, mul_nonneg hx0 hd0]

/-- **PREM-SIDED**: h_t ≤ F_t for every t and every direction, with X_t, Z_t of the actual path -/
theorem prem_sided (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) :
    ∀ t u, hT n t u ≤ Fs (decide (Odd t)) (XT n t) (ZT n t) u
  | 0, u => by
    obtain ⟨-, hX, hZ⟩ := XZ_init n
    have : decide (Odd 0) = false := by decide
    rw [this, hX, hZ]; exact prem_sided_base n hn u
  | t + 1, u => by
    obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
    have ih := prem_sided n hn t
    have hpar : decide (Odd t) = !decide (Odd (t + 1)) := by
      rcases Nat.even_or_odd t with h | h
      · simp [Nat.not_odd_iff_even.2 h, h.add_one]
      · simp [h, Nat.not_odd_iff_even.2 h.add_one]
    have hX' : XT n (t + 1) = (n (t + 1) + 1) * XT n t + (if decide (Odd (t + 1)) then n (t + 1) else 0) := by
      rw [XT_succ]; simp
    have hZ' : ZT n (t + 1) = (n (t + 1) + 1) * ZT n t + (if decide (Odd (t + 1)) then 0 else n (t + 1)) := by
      rw [ZT_succ]
      by_cases h : Odd (t + 1)
      · simp [h, Nat.not_even_iff_odd.2 h]
      · simp [h, Nat.not_odd_iff_even.1 h]
    obtain ⟨s1, s2⟩ := prem_sided_step n hn (decide (Odd (t + 1))) (XT n t) (ZT n t) (n (t + 1)) (hn _) hZ hXZ
      _ _ hX' hZ'
    rw [S64_eq n hn t u]
    have hx := hn (t + 1)
    apply max_le
    · have := ih u; rw [hpar] at this
      exact le_trans (by nlinarith) (s1 u)
    · have := ih (-u); rw [hpar] at this
      exact le_trans (by nlinarith) (s2 u)

/-- **axis bounds**: h_t(±e_j) ≤ X_t on the larger side, X_t - 1 on the smaller (even t: larger = positive) -/
theorem axis_bound (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) :
    hT n t (1, 0) ≤ (if decide (Odd t) then XT n t - 1 else XT n t) ∧
      hT n t (0, 1) ≤ (if decide (Odd t) then XT n t - 1 else XT n t) ∧
      hT n t (-1, 0) ≤ (if decide (Odd t) then XT n t else XT n t - 1) ∧
      hT n t (0, -1) ≤ (if decide (Odd t) then XT n t else XT n t - 1) := by
  have h := prem_sided n hn t
  refine ⟨le_trans (h _) ?_, le_trans (h _) ?_, le_trans (h _) ?_, le_trans (h _) ?_⟩ <;>
    cases decide (Odd t) <;> simp [Fs, FsE] <;> norm_num

/-! ### DIAG -/

/-- **DIAG** for every t: h_t(±(1,1)) ≤ Π_t - 1 -/
theorem diag (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, hT n t (1, 1) ≤ PiT n t - 1 ∧ hT n t (-1, -1) ≤ PiT n t - 1
  | 0 => by
    obtain ⟨hP, -, -⟩ := XZ_init n
    rw [hP]; have := DIAG_base (n 0) (hn 0); simp only [add_sub_cancel_right]; exact this
  | t + 1 => by
    obtain ⟨hp, hq⟩ := diag n hn t
    have hP2 := (XZ_bounds n hn t).1
    have hx := hn (t + 1)
    rw [PiT_succ]
    have e1 := S64_eq n hn t (1, 1); have e2 := S64_eq n hn t (-1, -1)
    simp only [c1t, mn, Prod.neg_mk, neg_neg] at e1 e2
    norm_num at e1 e2
    rw [e1, e2]
    constructor <;> apply max_le <;> nlinarith

/-! ### the mixed-sign recurrence and the Lemma S68 claim -/

/-- **mixed-sign recurrence**: p = h_t(x, -z), q = h_t(-x, z), x, z ≥ 0 -/
theorem mixed_rec (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    hT n (t + 1) (x, -z) = max (n (t + 1) * hT n t (x, -z) + (n (t + 1) + 1) * x)
        ((n (t + 1) + 1) * hT n t (-x, z) + n (t + 1) * z) ∧
      hT n (t + 1) (-x, z) = max (n (t + 1) * hT n t (-x, z) + (n (t + 1) + 1) * z)
        ((n (t + 1) + 1) * hT n t (x, -z) + n (t + 1) * x) := by
  have hn1 := hn (t + 1)
  have e1 := S64_eq n hn t (x, -z); have e2 := S64_eq n hn t (-x, z)
  simp only [Prod.neg_mk, neg_neg] at e1 e2
  constructor
  · rw [e1]; unfold c1t mn
    rw [max_eq_left hx, max_eq_right (by linarith : -z ≤ 0), min_eq_right (by linarith : -z ≤ x),
      max_eq_left (by nlinarith : n (t + 1) * -z + 0 ≤ n (t + 1) * x + x)]
    congr 1 <;> ring
  · rw [e2]; unfold c1t mn
    rw [max_eq_left hz, max_eq_right (by linarith : -x ≤ 0), min_eq_left (by linarith : -x ≤ z),
      max_eq_right (by nlinarith : n (t + 1) * -x + 0 ≤ n (t + 1) * z + z)]
    congr 1 <;> ring

/-- the initial values p_0 = (n_0 + 1) x + n_0 z, q_0 = n_0 x + (n_0 + 1) z (x, z ≥ 0) -/
theorem mixed_init (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    hT n 0 (x, -z) = (n 0 + 1) * x + n 0 * z ∧ hT n 0 (-x, z) = n 0 * x + (n 0 + 1) * z := by
  have hN := hn 0
  have mem : ∀ p ∈ H0 (n 0), p ∈ Ht n 0 := fun p hp => hp
  constructor <;> apply le_antisymm
  · apply h_le; intro p hp
    simp only [Ht, H0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ip] <;> nlinarith
  · have := le_h (Ht n 0) (Ht_ne n 0) (x, -z) (n 0 + 1, -n 0) (mem _ (by simp [H0]))
    unfold hT; simp [ip] at this ⊢; linarith
  · apply h_le; intro p hp
    simp only [Ht, H0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ip] <;> nlinarith
  · have := le_h (Ht n 0) (Ht_ne n 0) (-x, z) (-n 0, n 0 + 1) (mem _ (by simp [H0]))
    unfold hT; simp [ip] at this ⊢; linarith

/-- **Lemma S68 claim (larger side)**: at u = (x, -z), x ≥ z ≥ 0, with β_t = X_t x + Z_t z:
even t: p_t = β_t and p_t - q_t ≥ x - z; odd t: q_t = β_t and q_t - p_t ≥ x - z -/
theorem S68_sided (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (x z : ℝ) (hz : 0 ≤ z) (hxz : z ≤ x) :
    ∀ t, (Even t → hT n t (x, -z) = XT n t * x + ZT n t * z ∧ x - z ≤ hT n t (x, -z) - hT n t (-x, z)) ∧
      (Odd t → hT n t (-x, z) = XT n t * x + ZT n t * z ∧ x - z ≤ hT n t (-x, z) - hT n t (x, -z))
  | 0 => by
    obtain ⟨-, hX, hZ⟩ := XZ_init n
    obtain ⟨hp, hq⟩ := mixed_init n hn x z (by linarith) hz
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [hp, hq, hX, hZ]; constructor <;> ring_nf <;> linarith
  | t + 1 => by
    obtain ⟨ihE, ihO⟩ := S68_sided n hn x z hz hxz t
    obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
    obtain ⟨e1, e2⟩ := mixed_rec n hn t x z (by linarith) hz
    have hx1 := hn (t + 1)
    rcases Nat.even_or_odd t with h | h
    · -- t even, t + 1 odd: q_{t+1} = β_{t+1}
      obtain ⟨hp, hd⟩ := ihE h
      have h1 : Odd (t + 1) := h.add_one
      have hX' : XT n (t + 1) = (n (t + 1) + 1) * XT n t + n (t + 1) := by rw [XT_succ]; simp [h1]
      have hZ' : ZT n (t + 1) = (n (t + 1) + 1) * ZT n t := by
        rw [ZT_succ]; simp [Nat.not_even_iff_odd.2 h1]
      refine ⟨fun h2 => absurd h2 (Nat.not_even_iff_odd.2 h1), fun _ => ?_⟩
      have hval : hT n (t + 1) (-x, z) = XT n (t + 1) * x + ZT n (t + 1) * z := by
        rw [e2, hX', hZ', hp, max_eq_right]
        · ring
        · nlinarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ n (t + 1)), mul_nonneg hz (by linarith : (0 : ℝ) ≤ ZT n t)]
      refine ⟨hval, ?_⟩
      rw [hval, e1, hX', hZ']
      have hq := hp ▸ hd
      rw [le_sub_comm]; apply max_le <;> nlinarith [mul_nonneg hz (by linarith : (0 : ℝ) ≤ ZT n t)]
    · -- t odd, t + 1 even: p_{t+1} = β_{t+1}
      obtain ⟨hq, hd⟩ := ihO h
      have h1 : Even (t + 1) := h.add_one
      have hX' : XT n (t + 1) = (n (t + 1) + 1) * XT n t := by
        rw [XT_succ]; simp [Nat.not_odd_iff_even.2 h1]
      have hZ' : ZT n (t + 1) = (n (t + 1) + 1) * ZT n t + n (t + 1) := by rw [ZT_succ]; simp [h1]
      refine ⟨fun _ => ?_, fun h2 => absurd h1 (Nat.not_even_iff_odd.2 h2)⟩
      have hval : hT n (t + 1) (x, -z) = XT n (t + 1) * x + ZT n (t + 1) * z := by
        rw [e1, hX', hZ', hq, max_eq_right]
        · ring
        · nlinarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ n (t + 1)), mul_nonneg hz (by linarith : (0 : ℝ) ≤ ZT n t)]
      refine ⟨hval, ?_⟩
      rw [hval, e2, hX', hZ']
      rw [le_sub_comm]; apply max_le <;> nlinarith [mul_nonneg hz (by linarith : (0 : ℝ) ≤ ZT n t)]

end EL.S64

namespace EL.S64
open EL.Support EL.Letters Finset

/-- the letter set is closed under the mirror (x, y) ↦ (y, x): same g, exchanged offsets (kernel check) -/
def mirrorOK : Bool :=
  letterData.all (fun l => letterData.any (fun l' => l'.gc == l.gc && l'.gn == l.gn && l'.ac == l.bc &&
    l'.an == l.bn && l'.bc == l.ac && l'.bn == l.an))

theorem mirror_ok : mirrorOK = true := by decide

/-- **mirror symmetry of the reachable sets**: (x, y) ∈ H_t ⇒ (y, x) ∈ H_t for every t -/
theorem Ht_mirror (n : ℕ → ℝ) : ∀ t, ∀ v ∈ Ht n t, (v.2, v.1) ∈ Ht n t
  | 0, v, hv => H0_mirror _ v hv
  | t + 1, v', hv' => by
    obtain ⟨i, -, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    have hm := List.all_eq_true.1 mirror_ok (L i) (List.get_mem _ _)
    obtain ⟨l', hl', he⟩ := List.any_eq_true.1 hm
    obtain ⟨j, hj⟩ := List.get_of_mem hl'
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := he
    refine mem_biUnion.2 ⟨j.cast length_letterData, mem_univ _, mem_image.2 ⟨(v.2, v.1), Ht_mirror n t v hv, ?_⟩⟩
    have hL : L (j.cast length_letterData) = l' := by
      rw [← hj]; rfl
    simp only [letAff, scal, Aff.app, hL, gR, vR, e1, e2, e3, e4, e5, e6]
    ext <;> simp <;> ring

end EL.S64
