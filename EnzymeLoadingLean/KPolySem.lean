/-
  Phase 08 (A1, A2): semantics of the packed polynomials of the letter generator.

  A packed monomial k = Σ_v e_v 16^v (v < 14) is evaluated as Π_{v<14} x_v ^ dig k v (`keyEval`), a packed polynomial as
  Σ c · keyEval (`kEval`).  Proved here:
  * digits: `add_digits` — if the digits of a and b add without carry below 16^N, the digits of a + b are the sums and
    the part above 16^N adds; `dig_pow` (the key of a single variable);
  * `keyEval_add` (multiplication = key addition without carry), `tdeg_add`, `noCarry_of_tdeg`;
  * the invariant `Good S d k`: no digit above 16^14, total degree ≤ d, only the variables of S occur; closed under
    carry-free addition (`good_add`);
  * evaluation of kmerge / padd (unconditional), scal, kneg, vP, kmul (keys pairwise without carry), wpow;
  * key bookkeeping: the keys of kmerge are keys of the inputs, those of kmul are sums of keys;
  * `kEval_unpack`: unpack keeps the value when only the digits of n and W occur;
  * `substKey_sound`, `kEval_substPoly`: substituting value 0 or n for distinct variables (≠ 0) keeps the value, the
    exponents go to n without carry.
-/
import EnzymeLoadingLean.LetterGen

namespace EL.LGen
open EL EL.S88

/-! ### digits -/

theorem dig_zero (k : Nat) : dig k 0 = k % 16 := by simp [dig]

theorem dig_succ (k v : Nat) : dig k (v + 1) = dig (k / 16) v := by
  unfold dig; rw [pow_succ', ← Nat.div_div_eq_div_mul]

theorem dig_lt (k v : Nat) : dig k v < 16 := Nat.mod_lt _ (by norm_num)

theorem add_digits : ∀ N a b, (∀ v < N, dig a v + dig b v < 16) →
    (∀ v < N, dig (a + b) v = dig a v + dig b v) ∧ (a + b) / 16 ^ N = a / 16 ^ N + b / 16 ^ N := by
  intro N
  induction N with
  | zero => intro a b _; simp
  | succ N ih =>
    intro a b h
    have h0 := h 0 (by omega)
    rw [dig_zero, dig_zero] at h0
    have hd : (a + b) / 16 = a / 16 + b / 16 := by omega
    have ih' := ih (a / 16) (b / 16) (fun v hv => by have := h (v + 1) (by omega); rwa [dig_succ, dig_succ] at this)
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases v with _ | v
      · simp only [dig_zero]; omega
      · rw [dig_succ, dig_succ, dig_succ, hd]; exact ih'.1 v (by omega)
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd]; exact ih'.2

theorem dig_pow (v w : Nat) : dig (16 ^ v) w = if w = v then 1 else 0 := by
  unfold dig
  rcases Nat.lt_or_ge v w with h | h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]; simp; omega
  · rw [Nat.pow_div h (by norm_num)]
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e; simp
    · obtain ⟨d, hd⟩ : ∃ d, v - w = d + 1 := ⟨v - w - 1, by omega⟩
      rw [hd, pow_succ]; simp; omega

theorem dig_zero_key (v : Nat) : dig 0 v = 0 := by simp [dig]

/-! ### evaluation -/

def NV : Nat := 14

noncomputable def keyEval (x : Nat → ℝ) (k : Nat) : ℝ := ∏ v ∈ Finset.range NV, x v ^ dig k v

def tdeg (k : Nat) : Nat := ∑ v ∈ Finset.range NV, dig k v

noncomputable def kEval (x : Nat → ℝ) (p : KPoly) : ℝ := (p.map (fun t => (t.1 : ℝ) * keyEval x t.2)).sum

def noCarry (a b : Nat) : Prop := ∀ v < NV, dig a v + dig b v < 16

theorem keyEval_add (x : Nat → ℝ) (a b : Nat) (h : noCarry a b) : keyEval x (a + b) = keyEval x a * keyEval x b := by
  have hd := (add_digits NV a b h).1
  unfold keyEval; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro v hv
  rw [hd v (Finset.mem_range.1 hv), pow_add]

theorem tdeg_add (a b : Nat) (h : noCarry a b) : tdeg (a + b) = tdeg a + tdeg b := by
  have hd := (add_digits NV a b h).1
  unfold tdeg; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v hv; exact hd v (Finset.mem_range.1 hv)

theorem dig_le_tdeg (k v : Nat) (hv : v < NV) : dig k v ≤ tdeg k :=
  Finset.single_le_sum (f := fun w => dig k w) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hv)

theorem noCarry_of_tdeg (a b : Nat) (h : tdeg a + tdeg b ≤ 15) : noCarry a b := by
  intro v hv; have := dig_le_tdeg a v hv; have := dig_le_tdeg b v hv; omega

/-- the invariant of the generator keys -/
def Good (S : List Nat) (d : Nat) (k : Nat) : Prop :=
  k / 16 ^ NV = 0 ∧ tdeg k ≤ d ∧ ∀ v < NV, v ∉ S → dig k v = 0

theorem good_add (S : List Nat) (a b k1 k2 : Nat) (h1 : Good S a k1) (h2 : Good S b k2) (hab : a + b ≤ 15) :
    noCarry k1 k2 ∧ Good S (a + b) (k1 + k2) := by
  have hc := noCarry_of_tdeg k1 k2 (by have := h1.2.1; have := h2.2.1; omega)
  obtain ⟨hd, hh⟩ := add_digits NV k1 k2 hc
  refine ⟨hc, by rw [hh, h1.1, h2.1], by rw [tdeg_add _ _ hc]; have := h1.2.1; have := h2.2.1; omega, ?_⟩
  intro v hv hS; rw [hd v hv, h1.2.2 v hv hS, h2.2.2 v hv hS]

theorem good_mono (S : List Nat) (a b k : Nat) (h : Good S a k) (hab : a ≤ b) : Good S b k :=
  ⟨h.1, h.2.1.trans hab, h.2.2⟩

theorem good_zero (S : List Nat) (d : Nat) : Good S d 0 := by
  refine ⟨by simp, by simp [tdeg, dig_zero_key], fun v _ _ => dig_zero_key v⟩

theorem tdeg_pow (v : Nat) (hv : v < NV) : tdeg (16 ^ v) = 1 := by
  unfold tdeg; simp only [dig_pow]
  rw [Finset.sum_ite_eq' (Finset.range NV) v (fun _ => 1)]; simp [Finset.mem_range.2 hv]

theorem good_pow (S : List Nat) (v : Nat) (hv : v < NV) (hS : v ∈ S) : Good S 1 (16 ^ v) := by
  refine ⟨Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hv), (tdeg_pow v hv).le, fun w _ hw => ?_⟩
  rw [dig_pow]; split_ifs with h
  · subst h; exact absurd hS hw
  · rfl

/-- all keys of a packed polynomial satisfy `Good S d` -/
def PG (S : List Nat) (d : Nat) (p : KPoly) : Prop := ∀ t ∈ p, Good S d t.2

theorem PG_mono (S : List Nat) (a b : Nat) (p : KPoly) (h : PG S a p) (hab : a ≤ b) : PG S b p :=
  fun t ht => good_mono S a b _ (h t ht) hab

/-! ### the operations -/

theorem kEval_nil (x : Nat → ℝ) : kEval x [] = 0 := rfl

theorem kEval_cons (x : Nat → ℝ) (t : Int × Nat) (p : KPoly) :
    kEval x (t :: p) = t.1 * keyEval x t.2 + kEval x p := by simp [kEval]

theorem kmergeIn_eval (x : Nat → ℝ) (t : Int × Nat) (p : KPoly) (rec : KPoly → KPoly)
    (hrec : ∀ r, kEval x (rec r) = kEval x p + kEval x r) :
    ∀ q, kEval x (kmerge.kmergeIn t p rec q) = t.1 * keyEval x t.2 + kEval x p + kEval x q := by
  intro q
  induction q with
  | nil => simp [kmerge.kmergeIn, kEval_cons, kEval_nil]
  | cons s q ih =>
    unfold kmerge.kmergeIn
    by_cases h1 : t.2 = s.2
    · have hb : (t.2 == s.2) = true := by simpa using h1
      rw [if_pos hb]
      by_cases h2 : t.1 + s.1 = 0
      · have hb2 : (t.1 + s.1 == 0) = true := by simpa using h2
        rw [if_pos hb2, hrec, kEval_cons, h1]
        have : (t.1 : ℝ) + s.1 = 0 := by exact_mod_cast h2
        linear_combination (-keyEval x s.2) * this
      · have hb2 : (t.1 + s.1 == 0) = false := by simpa using h2
        rw [if_neg (by simp [hb2]), kEval_cons, hrec, kEval_cons, h1]; push_cast; ring
    · have hb : (t.2 == s.2) = false := by simpa using h1
      rw [if_neg (by simp [hb])]
      split_ifs
      · rw [kEval_cons, hrec, kEval_cons]; ring
      · rw [kEval_cons, ih, kEval_cons]; ring

theorem kEval_kmerge (x : Nat → ℝ) : ∀ p q, kEval x (kmerge p q) = kEval x p + kEval x q
  | [], q => by simp [kmerge, kEval_nil]
  | t :: p, q => by
    rw [kmerge, kmergeIn_eval x t p (kmerge p) (fun r => kEval_kmerge x p r) q, kEval_cons]

theorem kEval_padd (x : Nat → ℝ) (p q : KPoly) : kEval x (padd p q) = kEval x p + kEval x q := kEval_kmerge x p q

theorem kmergeIn_keys (t : Int × Nat) (p : KPoly) (rec : KPoly → KPoly)
    (hrec : ∀ r, ∀ u ∈ rec r, ∃ w ∈ p ++ r, w.2 = u.2) :
    ∀ q, ∀ u ∈ kmerge.kmergeIn t p rec q, ∃ w ∈ (t :: p) ++ q, w.2 = u.2 := by
  intro q
  induction q with
  | nil => intro u hu; simp only [kmerge.kmergeIn] at hu; exact ⟨u, by simp [hu], rfl⟩
  | cons s q ih =>
    intro u hu
    unfold kmerge.kmergeIn at hu
    split_ifs at hu with h1 h2 h3
    · obtain ⟨w, hw, e⟩ := hrec q u hu
      exact ⟨w, by simp at hw ⊢; tauto, e⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨s, by simp, rfl⟩
      · obtain ⟨w, hw, e⟩ := hrec q u hu; exact ⟨w, by simp at hw ⊢; tauto, e⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨u, by simp, rfl⟩
      · obtain ⟨w, hw, e⟩ := hrec (s :: q) u hu; exact ⟨w, by simp at hw ⊢; tauto, e⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨u, by simp, rfl⟩
      · obtain ⟨w, hw, e⟩ := ih u hu; exact ⟨w, by simp at hw ⊢; tauto, e⟩

theorem kmerge_keys : ∀ p q, ∀ u ∈ kmerge p q, ∃ w ∈ p ++ q, w.2 = u.2
  | [], q => fun u hu => ⟨u, by simpa [kmerge] using hu, rfl⟩
  | t :: p, q => by
    rw [kmerge]; exact kmergeIn_keys t p (kmerge p) (fun r => kmerge_keys p r) q

theorem PG_kmerge (S : List Nat) (d : Nat) (p q : KPoly) (hp : PG S d p) (hq : PG S d q) : PG S d (kmerge p q) := by
  intro u hu
  obtain ⟨w, hw, e⟩ := kmerge_keys p q u hu
  rw [← e]; rcases List.mem_append.1 hw with h | h
  exacts [hp w h, hq w h]

theorem kEval_scal (x : Nat → ℝ) (c : Int) (p : KPoly) : kEval x (scal c p) = c * kEval x p := by
  unfold scal; split_ifs with h
  · subst h; simp [kEval_nil]
  · induction p with
    | nil => simp [kEval_nil]
    | cons t p ih => simp only [List.map_cons, kEval_cons, ih]; push_cast; ring

theorem PG_scal (S : List Nat) (d : Nat) (c : Int) (p : KPoly) (hp : PG S d p) : PG S d (scal c p) := by
  unfold scal; split_ifs
  · intro u hu; simp at hu
  · intro u hu; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu; exact hp w hw

theorem kEval_kneg (x : Nat → ℝ) (p : KPoly) : kEval x (kneg p) = - kEval x p := by
  induction p with
  | nil => simp [kneg, kEval_nil]
  | cons t p ih => simp only [kneg, List.map_cons, kEval_cons] at ih ⊢; rw [ih]; push_cast; ring

theorem PG_kneg (S : List Nat) (d : Nat) (p : KPoly) (hp : PG S d p) : PG S d (kneg p) := by
  intro u hu; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu; exact hp w hw

theorem keyEval_pow (x : Nat → ℝ) (v : Nat) (hv : v < NV) : keyEval x (16 ^ v) = x v := by
  unfold keyEval; simp only [dig_pow, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_eq' (Finset.range NV) v x]; simp [Finset.mem_range.2 hv]

theorem keyEval_zero (x : Nat → ℝ) : keyEval x 0 = 1 := by simp [keyEval, dig_zero_key]

theorem kEval_vP (x : Nat → ℝ) (v : Nat) (hv : v < NV) : kEval x (vP v) = x v := by
  simp [vP, kEval, keyEval_pow x v hv]

theorem kEval_one (x : Nat → ℝ) : kEval x one = 1 := by simp [one, kEval, keyEval_zero]

theorem PG_vP (S : List Nat) (v : Nat) (hv : v < NV) (hS : v ∈ S) : PG S 1 (vP v) := by
  intro u hu; simp [vP] at hu; subst hu; exact good_pow S v hv hS

theorem PG_one (S : List Nat) (d : Nat) : PG S d one := by
  intro u hu; simp [one] at hu; subst hu; exact good_zero S d

theorem kEval_kmul (x : Nat → ℝ) (p q : KPoly) (h : ∀ t ∈ p, ∀ s ∈ q, noCarry t.2 s.2) :
    kEval x (kmul p q) = kEval x p * kEval x q := by
  induction p with
  | nil => simp [kmul, kEval_nil]
  | cons t p ih =>
    simp only [kmul, List.foldr] at ih ⊢
    rw [kEval_kmerge, ih (fun t' ht' s hs => h t' (List.mem_cons_of_mem _ ht') s hs), kEval_cons, add_mul]
    congr 1
    unfold kEval; rw [List.map_map, ← List.sum_map_mul_left]
    apply congrArg; apply List.map_congr_left; intro s hs
    simp only [Function.comp_apply]
    rw [keyEval_add x _ _ (h t List.mem_cons_self s hs)]; push_cast; ring

theorem PG_kmul (S : List Nat) (a b : Nat) (p q : KPoly) (hp : PG S a p) (hq : PG S b q) (hab : a + b ≤ 15) :
    PG S (a + b) (kmul p q) ∧ ∀ t ∈ p, ∀ s ∈ q, noCarry t.2 s.2 := by
  refine ⟨?_, fun t ht s hs => (good_add S a b _ _ (hp t ht) (hq s hs) hab).1⟩
  induction p with
  | nil => intro u hu; simp [kmul] at hu
  | cons t p ih =>
    simp only [kmul, List.foldr] at ih ⊢
    apply PG_kmerge
    · intro u hu; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      exact (good_add S a b _ _ (hp t List.mem_cons_self) (hq s hs) hab).2
    · exact ih (fun t' ht' => hp t' (List.mem_cons_of_mem _ ht'))

theorem kEval_kmul_of (x : Nat → ℝ) (S : List Nat) (a b : Nat) (p q : KPoly) (hp : PG S a p) (hq : PG S b q)
    (hab : a + b ≤ 15) : kEval x (kmul p q) = kEval x p * kEval x q :=
  kEval_kmul x p q (PG_kmul S a b p q hp hq hab).2

theorem wpow_sound (x : Nat → ℝ) (S : List Nat) (h1 : 1 ∈ S) :
    ∀ k, k ≤ 15 → PG S k (wpow k) ∧ kEval x (wpow k) = x 1 ^ k
  | 0, _ => ⟨PG_one S 0, by simp [wpow, kEval_one]⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := wpow_sound x S h1 k (by omega)
    have hv := PG_vP S 1 (by decide) h1
    refine ⟨by have := (PG_kmul S 1 k _ _ hv ih1 (by omega)).1; rwa [Nat.add_comm] at this, ?_⟩
    rw [wpow, kEval_kmul_of x S 1 k _ _ hv ih1 (by omega), kEval_vP x 1 (by decide), ih2]; ring

/-! ### unpack -/

theorem monoEval_two (x : Nat → ℝ) (a b : Nat) : monoEval x (trimZeros [a, b]) = x 0 ^ a * x 1 ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [trimZeros, monoEval]
    · have ha' : (a == 0) = false := by simpa using Nat.pos_iff_ne_zero.1 ha
      have : trimZeros [a, 0] = [a] := by simp [trimZeros, List.dropWhile, ha']
      rw [this]; simp [monoEval]
  · have hb' : (b == 0) = false := by simpa using Nat.pos_iff_ne_zero.1 hb
    have : trimZeros [a, b] = [a, b] := by simp [trimZeros, List.dropWhile, hb']
    rw [this]; simp [monoEval]

/-! ### digit expansions -/

theorem digit_sum : ∀ N k, k < 16 ^ N → k = ∑ v ∈ Finset.range N, dig k v * 16 ^ v := by
  intro N
  induction N with
  | zero => intro k hk; simp at hk; simp [hk]
  | succ N ih =>
    intro k hk
    have h1 : k / 16 < 16 ^ N := by rw [pow_succ] at hk; omega
    have := ih (k / 16) h1
    rw [Finset.sum_range_succ']
    simp only [dig_succ, pow_succ, pow_zero, mul_one, dig_zero]
    have e : ∑ v ∈ Finset.range N, dig (k / 16) v * (16 ^ v * 16) = 16 * ∑ v ∈ Finset.range N, dig (k / 16) v * 16 ^ v := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    rw [e, ← this]; omega

theorem dig_of_sum : ∀ N (d : ℕ → ℕ), (∀ v < N, d v < 16) →
    (∑ v ∈ Finset.range N, d v * 16 ^ v) < 16 ^ N ∧ ∀ w < N, dig (∑ v ∈ Finset.range N, d v * 16 ^ v) w = d w := by
  intro N
  induction N with
  | zero => intro d _; simp
  | succ N ih =>
    intro d hd
    obtain ⟨hb, hdig⟩ := ih (fun v => d (v + 1)) (fun v hv => hd (v + 1) (by omega))
    have e : ∑ v ∈ Finset.range (N + 1), d v * 16 ^ v = d 0 + 16 * ∑ v ∈ Finset.range N, d (v + 1) * 16 ^ v := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro v _; ring
    have h0 := hd 0 (by omega)
    rw [e]
    have hlt : d 0 + 16 * ∑ v ∈ Finset.range N, d (v + 1) * 16 ^ v < 16 ^ (N + 1) := by
      rw [pow_succ]; omega
    refine ⟨hlt, fun w hw => ?_⟩
    rcases w with _ | w
    · rw [dig_zero]; omega
    · rw [dig_succ]
      have : (d 0 + 16 * ∑ v ∈ Finset.range N, d (v + 1) * 16 ^ v) / 16 = ∑ v ∈ Finset.range N, d (v + 1) * 16 ^ v := by
        omega
      rw [this]; exact hdig w (by omega)

/-- only the digits of n (variable 0) and W (variable 1) -/
def NW (k : Nat) : Prop := k / 16 ^ NV = 0 ∧ ∀ v < NV, 2 ≤ v → dig k v = 0

theorem keyEval_NW (x : Nat → ℝ) (k : Nat) (h : NW k) : keyEval x k = x 0 ^ dig k 0 * x 1 ^ dig k 1 := by
  unfold keyEval NV
  rw [← Finset.prod_range_mul_prod_Ico _ (show 2 ≤ 14 by norm_num)]
  have : ∏ v ∈ Finset.Ico 2 14, x v ^ dig k v = 1 := by
    apply Finset.prod_eq_one; intro v hv; rw [Finset.mem_Ico] at hv; rw [h.2 v (by unfold NV; omega) hv.1]; simp
  rw [this, mul_one]; simp [Finset.prod_range_succ]

theorem NW_lt (k : Nat) (h : NW k) : k < 256 := by
  have hk : k < 16 ^ NV := by have := h.1; rw [Nat.div_eq_zero_iff] at this; rcases this with h' | h' <;> [simp at h'; exact h']
  rw [digit_sum NV k hk]; unfold NV
  rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ 14 by norm_num)]
  have : ∑ v ∈ Finset.Ico 2 14, dig k v * 16 ^ v = 0 := by
    apply Finset.sum_eq_zero; intro v hv; rw [Finset.mem_Ico] at hv; rw [h.2 v (by unfold NV; omega) hv.1]; simp
  rw [this, add_zero]; simp [Finset.sum_range_succ]
  have := dig_lt k 0; have := dig_lt k 1; omega

theorem kEval_unpack (x : Nat → ℝ) (p : KPoly) (h : ∀ t ∈ p, NW t.2) : Poly.eval x (unpack p) = kEval x p := by
  induction p with
  | nil => simp [unpack, Poly.eval, kEval_nil]
  | cons t p ih =>
    simp only [unpack, List.map_cons] at ih ⊢
    rw [Poly.eval, kEval_cons, ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    have hNW := h t List.mem_cons_self
    have hlt := NW_lt _ hNW
    rw [if_pos hlt, monoEval_two, keyEval_NW x _ hNW, dig_zero]
    have : dig t.2 1 = t.2 / 16 := by unfold dig; simp; omega
    rw [this]

/-! ### substitution of corner values -/

/-- the valuation after substituting c·x₀ for the assigned variables -/
noncomputable def substVal (x : Nat → ℝ) (asg : List (Nat × Nat)) : Nat → ℝ :=
  fun v => match asg.lookup v with | some c => (c : ℝ) * x 0 | none => x v

/-- the assignment is admissible: distinct variables 2..13, values 0 or 1 -/
def AsgOK (asg : List (Nat × Nat)) : Prop :=
  (asg.map Prod.fst).Nodup ∧ ∀ q ∈ asg, 2 ≤ q.1 ∧ q.1 < NV ∧ q.2 ≤ 1

/-- the new digits: the exponents of the variables with value 1 move to n -/
def newDig (asg : List (Nat × Nat)) (k : Nat) (v : Nat) : Nat :=
  if v = 0 then dig k 0 + ((asg.filter (fun q => q.2 == 1)).map (fun q => dig k q.1)).sum
  else if (v, 1) ∈ asg then 0 else dig k v

theorem lookup_of_mem (asg : List (Nat × Nat)) (hn : (asg.map Prod.fst).Nodup) (q : Nat × Nat) (hq : q ∈ asg) :
    asg.lookup q.1 = some q.2 := by
  induction asg with
  | nil => simp at hq
  | cons r asg ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [List.lookup]
    · have hne : q.1 ≠ r.1 := fun e => hn.1 ⟨q, hq, e⟩
      simp only [List.lookup]; rw [show (q.1 == r.1) = false by simpa using hne]; exact ih hn.2 hq

theorem lookup_none (asg : List (Nat × Nat)) (v : Nat) (h : ∀ q ∈ asg, q.1 ≠ v) : asg.lookup v = none := by
  induction asg with
  | nil => rfl
  | cons r asg ih =>
    simp only [List.lookup]
    rw [show (v == r.1) = false by simpa using (h r List.mem_cons_self).symm]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem substKey_num (asg : List (Nat × Nat)) (hA : AsgOK asg) (k : Nat) (hk : k < 16 ^ NV) :
    asg.foldr (fun q acc => if q.2 == 1 then acc - dig k q.1 * 16 ^ q.1 + dig k q.1 else acc) k =
      ∑ v ∈ Finset.range NV, newDig asg k v * 16 ^ v := by
  induction asg with
  | nil =>
    simp only [List.foldr]; conv_lhs => rw [digit_sum NV k hk]
    apply Finset.sum_congr rfl; intro v _; unfold newDig; split_ifs with h <;> simp_all
  | cons q asg ih =>
    obtain ⟨hn, hq⟩ := hA
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    have hA' : AsgOK asg := ⟨hn.2, fun r hr => hq r (List.mem_cons_of_mem _ hr)⟩
    have hq1 := hq q List.mem_cons_self
    have hnot : ∀ r ∈ asg, r.1 ≠ q.1 := fun r hr e => hn.1 ⟨r, hr, e⟩
    simp only [List.foldr]; rw [ih hA']
    -- pointwise comparison of the new digits before and after q
    have hv0 : q.1 ≠ 0 := by omega
    have hqmem : ∀ c, (q.1, c) ∉ asg := fun c hc => hnot _ hc rfl
    by_cases h1 : q.2 = 1
    · rw [if_pos (by simpa using h1)]
      have hq' : q = (q.1, 1) := by ext <;> simp [h1]
      have hb1 : (q.2 == 1) = true := by simpa using h1
      have e0 : newDig (q :: asg) k 0 = newDig asg k 0 + dig k q.1 := by
        unfold newDig; simp only [if_true, List.filter_cons, hb1, ite_true, List.map_cons, List.sum_cons]; ring
      have eq1 : newDig (q :: asg) k q.1 = 0 := by
        unfold newDig; rw [if_neg hv0, if_pos (by rw [← hq']; exact List.mem_cons_self)]
      have eq2 : newDig asg k q.1 = dig k q.1 := by unfold newDig; rw [if_neg hv0, if_neg (hqmem 1)]
      have eo : ∀ v, v ≠ 0 → v ≠ q.1 → newDig (q :: asg) k v = newDig asg k v := by
        intro v hv hvq; unfold newDig; rw [if_neg hv, if_neg hv]
        have : (v, 1) ∈ q :: asg ↔ (v, 1) ∈ asg := by
          simp only [List.mem_cons]; constructor
          · rintro (e | e)
            · exact absurd (congrArg Prod.fst e) hvq
            · exact e
          · exact Or.inr
        by_cases hm : (v, 1) ∈ asg
        · rw [if_pos (this.2 hm), if_pos hm]
        · rw [if_neg (fun h => hm (this.1 h)), if_neg hm]
      have hpt : ∀ v ∈ Finset.range NV, newDig (q :: asg) k v * 16 ^ v + (if v = q.1 then dig k q.1 * 16 ^ v else 0) =
          newDig asg k v * 16 ^ v + (if v = 0 then dig k q.1 else 0) := by
        intro v _
        by_cases hv : v = 0
        · subst hv; rw [e0, if_neg (fun e => hv0 e.symm), if_pos rfl]; ring
        · by_cases hvq : v = q.1
          · subst hvq; rw [eq1, eq2, if_pos rfl, if_neg hv0]; ring
          · rw [eo v hv hvq, if_neg hvq, if_neg hv]
      have hs := Finset.sum_congr rfl hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq'] at hs
      simp only [Finset.mem_range, show q.1 < NV from hq1.2.1, show 0 < NV by decide, if_true] at hs
      have hle : dig k q.1 * 16 ^ q.1 ≤ ∑ v ∈ Finset.range NV, newDig asg k v * 16 ^ v := by
        have : newDig asg k q.1 = dig k q.1 := by unfold newDig; simp [hv0, hqmem]
        rw [← this]
        exact Finset.single_le_sum (f := fun v => newDig asg k v * 16 ^ v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hq1.2.1)
      omega
    · rw [if_neg (by simpa using h1)]
      apply Finset.sum_congr rfl; intro v _
      have hq2 : q.2 = 0 := by omega
      have hb1 : (q.2 == 1) = false := by simp [hq2]
      unfold newDig
      by_cases hv : v = 0
      · subst hv; simp only [if_true, List.filter_cons, hb1, Bool.false_eq_true, ite_false]
      · rw [if_neg hv, if_neg hv]
        have : (v, 1) ∈ q :: asg ↔ (v, 1) ∈ asg := by
          simp only [List.mem_cons]; constructor
          · rintro (e | e)
            · rw [← e] at hq2; simp at hq2
            · exact e
          · exact Or.inr
        by_cases hm : (v, 1) ∈ asg
        · rw [if_pos (this.2 hm), if_pos hm]
        · rw [if_neg (fun h => hm (this.1 h)), if_neg hm]

/-- the variables with value 1 -/
def A1 (asg : List (Nat × Nat)) : Finset Nat := (Finset.range NV).filter (fun v => (v, 1) ∈ asg)

theorem sum_A1 (asg : List (Nat × Nat)) (hA : AsgOK asg) (k : Nat) :
    ((asg.filter (fun q => q.2 == 1)).map (fun q => dig k q.1)).sum = ∑ v ∈ A1 asg, dig k v := by
  set L := (asg.filter (fun q => q.2 == 1)).map Prod.fst with hL
  have hnd : L.Nodup := (List.Sublist.map _ List.filter_sublist).nodup hA.1
  have hfs : L.toFinset = A1 asg := by
    ext v; simp only [List.mem_toFinset, hL, List.mem_map, List.mem_filter, A1, Finset.mem_filter, Finset.mem_range,
      beq_iff_eq]
    constructor
    · rintro ⟨q, ⟨hq, h1⟩, rfl⟩
      refine ⟨(hA.2 q hq).2.1, ?_⟩
      have : q = (q.1, 1) := by ext <;> simp [h1]
      rw [← this]; exact hq
    · rintro ⟨-, hv⟩; exact ⟨(v, 1), ⟨hv, rfl⟩, rfl⟩
  rw [← hfs, List.sum_toFinset _ hnd, hL, List.map_map]; rfl

theorem sum_A1_le (asg : List (Nat × Nat)) (k : Nat) : ∑ v ∈ A1 asg, dig k v ≤ tdeg k :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **substitution of corner values (one key)** -/
theorem substKey_sound (x : Nat → ℝ) (asg : List (Nat × Nat)) (hA : AsgOK asg) (S : List Nat) (d k : Nat)
    (hk : Good S d k) (hd : d ≤ 15) (h0 : dig k 0 = 0)
    (hcov : ∀ v < NV, 2 ≤ v → dig k v ≠ 0 → ∃ c, (v, c) ∈ asg) :
    match substKey asg k with
    | none => keyEval (substVal x asg) k = 0
    | some k' => NW k' ∧ keyEval (substVal x asg) k = keyEval x k' := by
  have hkl : k < 16 ^ NV := by
    have := hk.1; rw [Nat.div_eq_zero_iff] at this; rcases this with h' | h' <;> [simp at h'; exact h']
  unfold substKey
  by_cases hz : asg.any (fun q => q.2 == 0 && 0 < dig k q.1) = true
  · rw [if_pos hz]
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 hz
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    unfold keyEval
    apply Finset.prod_eq_zero (Finset.mem_range.2 (hA.2 q hq).2.1)
    simp only [substVal, lookup_of_mem asg hA.1 q hq, hq'.1, Nat.cast_zero, zero_mul]
    exact zero_pow (Nat.pos_iff_ne_zero.1 hq'.2)
  · rw [if_neg hz]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_exists, not_and] at hz
    rw [substKey_num asg hA k hkl]
    -- the new digits are digits
    have hnd : ∀ v < NV, newDig asg k v < 16 := by
      intro v hv; unfold newDig; split_ifs with h1
      · rw [sum_A1 asg hA, h0]; have := sum_A1_le asg k; have := hk.2.1; omega
      · omega
      · exact dig_lt k v
    obtain ⟨hlt, hdig⟩ := dig_of_sum NV (newDig asg k) hnd
    -- which variables carry a digit
    have hone : ∀ v < NV, 2 ≤ v → dig k v ≠ 0 → (v, 1) ∈ asg := by
      intro v hv h2 hne
      obtain ⟨c, hc⟩ := hcov v hv h2 hne
      have hc1 := (hA.2 _ hc).2.2
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact absurd (Nat.pos_of_ne_zero hne) (hz _ hc rfl)
      · exact hc
    refine ⟨⟨Nat.div_eq_of_lt hlt, fun v hv h2 => ?_⟩, ?_⟩
    · rw [hdig v hv]; unfold newDig; rw [if_neg (by omega)]
      split_ifs with hm
      · rfl
      · by_contra hne; exact hm (hone v hv h2 hne)
    · -- both sides are x₀ ^ (Σ_{A1} digits) * x₁ ^ dig k 1
      have hlhs : ∀ v ∈ Finset.range NV, substVal x asg v ^ dig k v =
          (if v ∈ A1 asg then x 0 ^ dig k v else 1) * (if v = 1 then x 1 ^ dig k 1 else 1) := by
        intro v hv
        have hvN := Finset.mem_range.1 hv
        by_cases hm : v ∈ A1 asg
        · have hm' : (v, 1) ∈ asg := (Finset.mem_filter.1 hm).2
          have hv2 := (hA.2 _ hm').1
          rw [if_pos hm, if_neg (by omega)]; simp [substVal, lookup_of_mem asg hA.1 _ hm']
        · rw [if_neg hm]
          by_cases hv1 : v = 1
          · subst hv1
            rw [if_pos rfl]
            simp only [substVal, lookup_none asg 1 (fun q hq => by have := (hA.2 q hq).1; omega)]
            ring
          · rw [if_neg hv1, mul_one]
            have hz' : dig k v = 0 := by
              rcases Nat.lt_or_ge v 2 with h2 | h2
              · rw [show v = 0 by omega, h0]
              · by_contra hne
                exact hm (Finset.mem_filter.2 ⟨hv, hone v hvN h2 hne⟩)
            rw [hz', pow_zero]
      have hrhs : ∀ v ∈ Finset.range NV, x v ^ dig (∑ v ∈ Finset.range NV, newDig asg k v * 16 ^ v) v =
          (if v = 0 then x 0 ^ (∑ w ∈ A1 asg, dig k w) else 1) * (if v = 1 then x 1 ^ dig k 1 else 1) := by
        intro v hv
        have hvN := Finset.mem_range.1 hv
        rw [hdig v hvN]; unfold newDig
        by_cases h0' : v = 0
        · subst h0'; rw [if_pos rfl, if_pos rfl, if_neg (by norm_num), mul_one, h0, zero_add, sum_A1 asg hA]
        · rw [if_neg h0', if_neg h0', one_mul]
          by_cases hv1 : v = 1
          · subst hv1
            have : (1, 1) ∉ asg := fun h => by have := (hA.2 _ h).1; omega
            rw [if_neg this, if_pos rfl]
          · rw [if_neg hv1]
            split_ifs with hm
            · simp
            · rcases Nat.lt_or_ge v 2 with h2 | h2
              · omega
              · by_cases hne : dig k v = 0
                · simp [hne]
                · exact absurd (hone v hvN h2 hne) hm
      unfold keyEval
      rw [Finset.prod_congr rfl hlhs, Finset.prod_congr rfl hrhs, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_ite_mem, Finset.prod_ite_eq' (Finset.range NV) 0, if_pos (Finset.mem_range.2 (by decide))]
        rw [show Finset.range NV ∩ A1 asg = A1 asg from Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
        exact Finset.prod_pow_eq_pow_sum _ _ _

/-- **substitution of corner values (polynomial)** -/
theorem kEval_substPoly (x : Nat → ℝ) (asg : List (Nat × Nat)) (hA : AsgOK asg) (S : List Nat) (d : Nat)
    (hd : d ≤ 15) (p : KPoly) (hp : PG S d p) (h0 : ∀ t ∈ p, dig t.2 0 = 0)
    (hcov : ∀ t ∈ p, ∀ v < NV, 2 ≤ v → dig t.2 v ≠ 0 → ∃ c, (v, c) ∈ asg) :
    kEval (substVal x asg) p = kEval x (substPoly asg p) ∧ ∀ t ∈ substPoly asg p, NW t.2 := by
  induction p with
  | nil => simp [substPoly, kEval_nil]
  | cons t p ih =>
    have ih' := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) (fun u hu => h0 u (List.mem_cons_of_mem _ hu))
      (fun u hu => hcov u (List.mem_cons_of_mem _ hu))
    have hs := substKey_sound x asg hA S d t.2 (hp t List.mem_cons_self) hd (h0 t List.mem_cons_self)
      (hcov t List.mem_cons_self)
    simp only [substPoly, List.foldr] at ih' ⊢
    rw [kEval_cons]
    split
    · next h => rw [h] at hs; exact ⟨by rw [hs, ih'.1]; ring, fun u hu => ih'.2 u hu⟩
    · next k' h =>
      rw [h] at hs
      refine ⟨by rw [kEval_padd, kEval_cons, kEval_nil, hs.2, ih'.1]; ring, ?_⟩
      intro u hu
      obtain ⟨w, hw, e⟩ := kmerge_keys _ _ u hu
      rw [← e]; rcases List.mem_append.1 hw with hw | hw
      · simp at hw; rw [hw]; exact hs.1
      · exact ih'.2 w hw

end EL.LGen
