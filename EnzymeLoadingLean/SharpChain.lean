/-
  Phase 45: **the amplification along the cascade** (the numbers behind Theorem S54).

  zK = 1, zP = -p.  The top form of tier t has the value ± mg t with
      mg t = E + n_t (|z of the enzyme above| + (p or 1)) ,
  where E is the enzyme of the chain on tier t (the top form above, or K), and E is missing on the tier `i` whose forms take both signs.
  Each tier multiplies by about n_t + 1.  `chain_unsafe`: if mg L > W + 1 and mg m > (W + 1) p, the sign is wrong at some
  state with loading < 1/W.
-/
import EnzymeLoadingLean.CascadeFlip

set_option Elab.async false

namespace EL.Sharp
open Finset EL EL.Path EL.Cascade EL.Network

/-- the sign of the top form of tier t -/
def sg (i : ℕ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b] : ℕ → ℝ
  | 0 => if 0 = i then si else -1
  | t + 1 => if t + 1 = i then si else if b (t + 1) then -1 else -sg i si b t
/-- the enzyme on the other side of the step: P below a positive enzyme, K above a negative one -/
noncomputable def cs (p s : ℝ) : ℝ := if 0 < s then p else 1
/-- the amplitude of the top form of tier t -/
noncomputable def mg (n : ℕ → ℝ) (i : ℕ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b] (p ε : ℝ) : ℕ → ℝ
  | 0 => (if 0 = i then 0 else 1) + n 0 * (1 + p) - ε
  | t + 1 => (if t + 1 = i then 0 else if b (t + 1) then 1 else mg n i si b p ε t) + n (t + 1) * (mg n i si b p ε t + cs p (sg i si b t)) - ε

section
variable (n : ℕ → ℝ) (i : ℕ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b]

theorem sg_sq (hs : si = 1 ∨ si = -1) (t : ℕ) : sg i si b t = 1 ∨ sg i si b t = -1 := by
  induction t with
  | zero => unfold sg; split_ifs <;> simp [hs]
  | succ t ih => unfold sg; split_ifs <;> first | exact hs | exact Or.inr rfl | (rcases ih with h | h <;> rw [h] <;> simp)

theorem mg_cont (p : ℝ) (t : ℕ) : Continuous (fun ε => mg n i si b p ε t) := by
  induction t with
  | zero => unfold mg; fun_prop
  | succ t ih => unfold mg; split_ifs <;> fun_prop

theorem cs_pos (p s : ℝ) (hp : 0 < p) : 0 < cs p s := by unfold cs; split_ifs <;> linarith

theorem mg_pos (hn : ∀ u, 1 ≤ n u) (p : ℝ) (hp : 0 < p) (t : ℕ) : 0 < mg n i si b p 0 t := by
  induction t with
  | zero =>
    have := mul_pos (lt_of_lt_of_le one_pos (hn 0)) (by linarith : 0 < 1 + p)
    unfold mg; split_ifs <;> linarith
  | succ t ih =>
    have := mul_pos (lt_of_lt_of_le one_pos (hn (t + 1))) (add_pos ih (cs_pos p (sg i si b t) hp))
    unfold mg; split_ifs <;> linarith
end

/-- the low form of a tier of the chain: E = s e, top form -s M -/
theorem pick (s e M D : ℝ) (hs : s = 1 ∨ s = -1) (h1 : e < M) (h2 : M < e + D) (hM : 0 < M) :
    ∃ l, (l + s * e) * (-s * M) < 0 ∧ |(-s * M) - l| < D := by
  have hq1 : (M - D + e) / 2 < e := by linarith
  have hq2 : M - D < (M - D + e) / 2 := by linarith
  set q := (M - D + e) / 2
  have e1 : 0 < (e - q) * M := mul_pos (by linarith) hM
  rcases hs with rfl | rfl
  · refine ⟨-q, by nlinarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · refine ⟨q, by nlinarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
/-- the low form of the tier with both signs -/
theorem pick0 (s M D : ℝ) (hs : s = 1 ∨ s = -1) (h2 : M < D) (hM : 0 < M) : ∃ l, l * (s * M) < 0 ∧ |s * M - l| < D := by
  have hq : 0 < (D - M) / 2 := by linarith
  have e1 := mul_pos hq hM
  rcases hs with rfl | rfl
  · exact ⟨-((D - M) / 2), by nlinarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · exact ⟨(D - M) / 2, by nlinarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- a step of length < n D along a side of the hexagon -/
theorem side (n h l a p s M : ℝ) (hn : 0 < n) (hs : s = 1 ∨ s = -1) (ha : a = s * M) (hM : 0 < M) (hp : 0 < p) (h1 : |h - l| < n * (M + cs p s)) :
    ∃ c0 c1 : ℝ, |c0| < 1 ∧ |c1| < 1 ∧ |c0 + c1| < 1 ∧ h - l = n * (c0 * (a + p) + c1 * (1 + p)) := by
  have hD : 0 < M + cs p s := add_pos hM (cs_pos p s hp)
  set κ := (h - l) / (n * (M + cs p s)) with hκ
  have k1 : |κ| < 1 := by rw [hκ, abs_div, abs_of_pos (mul_pos hn hD), div_lt_one (mul_pos hn hD)]; exact h1
  have k2 : κ * (n * (M + cs p s)) = h - l := div_mul_cancel₀ _ (mul_pos hn hD).ne'
  rcases hs with rfl | rfl
  · refine ⟨κ, 0, k1, by simp, by simpa using k1, ?_⟩
    rw [← k2, ha]; simp only [cs]; norm_num; ring
  · refine ⟨-κ, κ, by rwa [abs_neg], k1, by simp, ?_⟩
    rw [← k2, ha]; simp only [cs]; norm_num; ring

/-- **the chain gives a state with the wrong sign** -/
theorem chain_unsafe (L : ℕ) (hL : 2 ≤ L) (n : ℕ → ℕ) (hn : ∀ u, 1 ≤ n u) (W p : ℝ) (hW : 0 < W) (hp : 0 < p)
    (i : ℕ) (hi : i ≤ L) (si : ℝ) (hs : si = 1 ∨ si = -1) (b : ℕ → Prop) [DecidablePred b] (hb0 : b 0) (hbi : ∀ t, i < t → ¬ b t)
    (hsL : sg i si b L = -1) (hML : W + 1 < mg (fun u => (n u : ℝ)) i si b p 0 L)
    (m : ℕ) (hm : m ≤ L) (hsm : sg i si b m = 1) (hMm : (W + 1) * p < mg (fun u => (n u : ℝ)) i si b p 0 m) :
    ∃ (k : Reaction (L + 1) n → ℝ) (x : Species (L + 1) n → ℝ), (net (L + 1) n).PosSteadyState k x ∧ x ∈ Om (L + 1) n W ∧
      (-1 : ℝ) ^ (net (L + 1) n).rank * er ((net (L + 1) n).jac k x) (net (L + 1) n).rank < 0 := by
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 < N u := fun u => lt_of_lt_of_le one_pos (hN1 u)
  -- E and D at ε
  let Ee : ℝ → ℕ → ℝ := fun ε t => if t = 0 then 1 else if b t then 1 else mg N i si b p ε (t - 1)
  let De : ℝ → ℕ → ℝ := fun ε t => if t = 0 then 1 + p else mg N i si b p ε (t - 1) + cs p (sg i si b (t - 1))
  have hmg : ∀ ε t, mg N i si b p ε t = (if t = i then 0 else Ee ε t) + N t * De ε t - ε := by
    intro ε t
    cases t with
    | zero => simp [mg, Ee, De]
    | succ t => simp only [mg, Ee, De]; simp
  have hDc : ∀ t, Continuous (fun ε => De ε t) := fun t => by
    have := mg_cont N i si b p (t - 1); simp only [De]; split_ifs <;> fun_prop
  have hEc : ∀ t, Continuous (fun ε => Ee ε t) := fun t => by
    have := mg_cont N i si b p (t - 1); simp only [Ee]; split_ifs <;> fun_prop
  have hD0 : ∀ t, 0 < De 0 t := fun t => by
    simp only [De]; split_ifs
    · linarith
    · exact add_pos (mg_pos N i si b hN1 p hp _) (cs_pos _ _ hp)
  have ev : ∀ᶠ ε in nhds (0 : ℝ), (∀ t ∈ range (L + 1), ε < N t * De ε t ∧ 0 < mg N i si b p ε t) ∧ W + 1 < mg N i si b p ε L ∧ (W + 1) * p < mg N i si b p ε m := by
    refine ((Filter.eventually_all_finset _).2 (fun t _ => ?_)).and
      (((mg_cont N i si b p L).continuousAt.eventually (lt_mem_nhds hML)).and ((mg_cont N i si b p m).continuousAt.eventually (lt_mem_nhds hMm)))
    refine Filter.Eventually.and ?_ ((mg_cont N i si b p t).continuousAt.eventually (lt_mem_nhds (mg_pos N i si b hN1 p hp t)))
    have hc : Continuous (fun ε => N t * De ε t - ε) := (continuous_const.mul (hDc t)).sub continuous_id
    have := hc.continuousAt.eventually (lt_mem_nhds (show 0 < N t * De 0 t - 0 by have := mul_pos (hN0 t) (hD0 t); linarith))
    exact this.mono (fun ε h => by linarith)
  obtain ⟨ε, ⟨h1, h2, h3⟩, hε⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hsg := sg_sq i si b hs
  let h : ℕ → ℝ := fun t => sg i si b t * mg N i si b p ε t
  -- the low forms and the steps
  have key : ∀ t, ∃ l c0 c1 : ℝ, t ≤ L → |c0| < 1 ∧ |c1| < 1 ∧ |c0 + c1| < 1 ∧ (t = 0 → c0 = 0) ∧ h t - l = N t * (c0 * (h (t - 1) + p) + c1 * (1 + p)) ∧
      (t = i → l * h t < 0) ∧ (t ≠ i → (l + if b t then 1 else h (t - 1)) * h t < 0) := by
    intro t
    by_cases ht : t ≤ L
    swap
    · exact ⟨0, 0, 0, fun h => absurd h ht⟩
    obtain ⟨a1, a2⟩ := h1 t (mem_range.2 (by omega))
    have hm1 := hmg ε t
    -- the low form
    obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l, (t = i → l * h t < 0) ∧ (t ≠ i → (l + if b t then 1 else h (t - 1)) * h t < 0) ∧ |h t - l| < N t * De ε t := by
      by_cases hti : t = i
      · rw [ite_eq_left hti] at hm1
        obtain ⟨l, x1, x2⟩ := pick0 (sg i si b t) (mg N i si b p ε t) (N t * De ε t) (hsg t) (by linarith) a2
        exact ⟨l, fun _ => x1, fun h => absurd hti h, x2⟩
      · rw [ite_eq_right hti] at hm1
        by_cases hbt : b t
        · have e1 : Ee ε t = 1 := by simp [Ee, hbt]
          have e2 : sg i si b t = -1 := by
            cases t with
            | zero => unfold sg; rw [ite_eq_right hti]
            | succ t => unfold sg; rw [ite_eq_right hti, ite_eq_left hbt]
          obtain ⟨l, x1, x2⟩ := pick 1 1 (mg N i si b p ε t) (N t * De ε t) (Or.inl rfl) (by linarith) (by linarith) a2
          refine ⟨l, fun h => absurd h hti, fun _ => ?_, ?_⟩
          · rw [ite_eq_left hbt]; simp only [h, e2]; simpa using x1
          · simp only [h, e2]; exact x2
        · have t0 : t ≠ 0 := by rintro rfl; exact hbt hb0
          obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
          have e1 : Ee ε (u + 1) = mg N i si b p ε u := by simp [Ee, hbt]
          have e2 : sg i si b (u + 1) = -sg i si b u := by rw [sg, ite_eq_right hti, ite_eq_right hbt]
          obtain ⟨l, x1, x2⟩ := pick (sg i si b u) (mg N i si b p ε u) (mg N i si b p ε (u + 1)) (N (u + 1) * De ε (u + 1)) (hsg u) (by linarith) (by linarith) a2
          refine ⟨l, fun h => absurd h hti, fun _ => ?_, ?_⟩
          · rw [ite_eq_right hbt]; simp only [h, e2]; exact x1
          · simp only [h, e2]; exact x2
    -- the step
    rcases Nat.eq_zero_or_pos t with t0 | t0
    · subst t0
      have hD : 0 < N 0 * (1 + p) := mul_pos (hN0 0) (by linarith)
      have e0 : De ε 0 = 1 + p := by simp [De]
      rw [e0] at hl3
      refine ⟨l, 0, (h 0 - l) / (N 0 * (1 + p)), fun _ => ⟨by simp, ?_, ?_, fun _ => rfl, ?_, hl1, hl2⟩⟩
      · rw [abs_div, abs_of_pos hD, div_lt_one hD]; exact hl3
      · rw [zero_add, abs_div, abs_of_pos hD, div_lt_one hD]; exact hl3
      · have := (hN0 0).ne'; have : (1 + p) ≠ 0 := by linarith
        field_simp; ring
    · have e0 : De ε t = mg N i si b p ε (t - 1) + cs p (sg i si b (t - 1)) := by simp [De, t0.ne']
      rw [e0] at hl3
      obtain ⟨c0, c1, y1, y2, y3, y4⟩ := side (N t) (h t) l (h (t - 1)) p (sg i si b (t - 1)) (mg N i si b p ε (t - 1)) (hN0 t) (hsg _) rfl
        (h1 (t - 1) (mem_range.2 (by omega))).2 hp hl3
      exact ⟨l, c0, c1, fun _ => ⟨y1, y2, y3, fun h => absurd h t0.ne', y4, hl1, hl2⟩⟩
  choose l c0 c1 hk using key
  exact unsafe_of_data L hL n hn W p hW l h c0 c1 (fun t ht => (hk t ht).1) (fun t ht => (hk t ht).2.1) (fun t ht => (hk t ht).2.2.1)
    ((hk 0 (by omega)).2.2.2.1 rfl) (fun t ht => (hk t ht).2.2.2.2.1) i hi ((hk i hi).2.2.2.2.2.1 rfl) b hb0 hbi
    (fun t ht hti => (hk t ht).2.2.2.2.2.2 hti) (by simp only [h, hsL]; linarith) m hm (by simp only [h, hsm]; linarith) hp
end EL.Sharp
