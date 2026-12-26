/-
  Phase 45: **Theorem S54 (sharpness) and Theorem 25** for the cascade network.

  The amplitudes mg of SharpChain are X + Y p.  Eliminating p from the two conditions gives a quadratic in z = W + 1:
    tier i ≤ L-1:       β = Y + (n_L + 1) X,                  δ = X + Y          (forms Q_i),
    last tier, T odd:   β = Y + n_L X,                        δ = Y              (form Q_L),
    last tier, T even:  β = Y + n_L (n_{L-1} + 1) X + n_L,    β - δ = n_L n_{L-1} X - n_L Y  (main form),
    T even, K also on tier 1 of the chain:  β = Y + n_L X,    δ = Y              (additional form).
  These are the forms of Theorem 25, so every one of them is attained.
-/
import EnzymeLoadingLean.SharpChain
import EnzymeLoadingLean.FormsXY

set_option Elab.async false

namespace EL.Sharp
open Finset EL EL.Path EL.Cascade EL.Network

/-! ### elimination of p -/

/-- z p < X + Y p and z < A + B p for some p > 0 -/
theorem elim (z X Y A B : ℝ) (hX : 0 < X) (hB : 0 < B) (h : Y < z → (z - Y) * (z - A) < B * X) :
    ∃ p, 0 < p ∧ z * p < X + Y * p ∧ z < A + B * p := by
  rcases le_or_gt z Y with hz | hz
  · refine ⟨|z - A| / B + 1, by positivity, ?_, ?_⟩
    · have : 0 < |z - A| / B + 1 := by positivity
      nlinarith
    · have e : B * (|z - A| / B + 1) = |z - A| + B := by field_simp
      rw [e]; have := le_abs_self (z - A); linarith
  · have hd : 0 < z - Y := by linarith
    have h0 : (z - A) / B < X / (z - Y) := by rw [div_lt_div_iff₀ hB hd]; linarith [h hz]
    have h1 : 0 < X / (z - Y) := div_pos hX hd
    obtain ⟨p, p1, p2⟩ := exists_between (max_lt h1 h0)
    have p3 := (le_max_left _ _).trans_lt p1
    have p4 := (le_max_right _ _).trans_lt p1
    refine ⟨p, p3, ?_, ?_⟩
    · have := (lt_div_iff₀ hd).1 p2; linarith
    · have := (div_lt_iff₀ hB).1 p4; linarith

theorem zstar_root (β δ : ℝ) (hd : δ ≤ β) (hβ : 0 ≤ β) : zstar β δ ^ 2 - β * zstar β δ - (β - δ) = 0 := by
  unfold zstar
  have hD : 0 ≤ β ^ 2 + 4 * β - 4 * δ := by nlinarith
  nlinarith [Real.sq_sqrt hD]

/-- below the largest root the form is negative -/
theorem neg_of_lt (β δ W : ℝ) (hd : δ ≤ β) (hβ : 0 ≤ β) (hW : 0 < W) (h : W < Wstar β δ) : (W + 1) ^ 2 - β * (W + 1) - (β - δ) < 0 := by
  have hr := zstar_root β δ hd hβ
  unfold Wstar at h
  set z := zstar β δ
  have h1 : W + 1 < z := by linarith
  have h2 : 0 < z := by linarith
  have h3 : z * ((W + 1) ^ 2 - β * (W + 1) - (β - δ)) = (W + 1 - z) * (z * (W + 1) + (β - δ)) := by linear_combination (W + 1) * hr
  have h4 : 0 < z * (W + 1) + (β - δ) := by have := mul_pos h2 (by linarith : 0 < W + 1); linarith
  by_contra hc
  push Not at hc
  have := mul_nonneg h2.le hc
  rw [h3] at this
  nlinarith

/-! ### the amplitudes in closed form -/

section
variable (n : ℕ → ℝ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b]

/-- the chain from K, before the tier with both signs: mg + (p or 1) = (Π + d) + (Π - d) p -/
theorem pre (i : ℕ) (hb : ∀ t, 1 ≤ t → ¬ b t) (p : ℝ) (t : ℕ) (ht : t < i) :
    sg i si b t = -(-1) ^ t ∧ mg n i si b p 0 t + cs p (sg i si b t) = (Pi n (t + 1) + d n (t + 1)) + c n (t + 1) * p := by
  induction t with
  | zero =>
    have h : ¬ 0 = i := by omega
    simp [sg, mg, h, cs, c, Pi, d, prI_succ, prI_self]; norm_num; ring
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h : ¬ t + 1 = i := by omega
    have hs : sg i si b (t + 1) = -(-1) ^ (t + 1) := by
      rw [sg, ite_eq_right h, ite_eq_right (hb _ (by omega)), h1, pow_succ]; ring
    refine ⟨hs, ?_⟩
    have e1 : Pi n (t + 1 + 1) = Pi n (t + 1) * (n (t + 1) + 1) := prI_succ n 0 (t + 1) (Nat.zero_le _)
    rw [hs, mg, ite_eq_right h, ite_eq_right (hb _ (by omega)), h2, c_succ n (t + 1), e1]
    have e2 : mg n i si b p 0 t = (Pi n (t + 1) + d n (t + 1)) + c n (t + 1) * p - cs p (sg i si b t) := by linarith
    rw [e2, h1]
    have e3 : d n (t + 1 + 1) = (n (t + 1) + 1) * d n (t + 1) + (-1) ^ (t + 1) := rfl
    rw [e3, pow_succ]
    rcases neg_one_pow_eq_or ℝ t with h' | h' <;> rw [h'] <;> simp [cs] <;> norm_num <;> ring

/-- the amplitude on the tier with both signs -/
theorem at_root (i : ℕ) (hb : ∀ t, 1 ≤ t → ¬ b t) (p : ℝ) : sg i si b i = si ∧ mg n i si b p 0 i = n i * ((Pi n i + d n i) + c n i * p) := by
  cases i with
  | zero => simp [sg, mg, c, Pi, d, prI_self]
  | succ i =>
    obtain ⟨-, h⟩ := pre n si b (i + 1) hb p i (by omega)
    refine ⟨by simp [sg], ?_⟩
    rw [mg, ite_eq_left rfl, h]; ring

/-- above a tier a of the chain: the signs alternate and the amplitudes follow the Horner recursion -/
theorem post (i a : ℕ) (hb : ∀ t, a < t → ¬ b t) (p : ℝ) (t : ℕ) (ht : a ≤ t) : (∀ u, a < u → u ≤ t → u ≠ i) →
    sg i si b t = sg i si b a * (-1) ^ (t + a) ∧
      mg n i si b p 0 t = mg n i si b p 0 a * prI n (a + 1) (t + 1) + WSI n (fun j => n j * cs p (sg i si b a * (-1) ^ (j + 1 + a))) (a + 1) (t + 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    rw [prI_self, WSI_empty, ← two_mul, pow_mul]; simp
  | succ t ht ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (fun u h1 h2 => hi u h1 (by omega))
    have h : ¬ t + 1 = i := hi _ (by omega) le_rfl
    refine ⟨?_, ?_⟩
    · rw [sg, ite_eq_right h, ite_eq_right (hb _ (by omega)), h1, show t + 1 + a = (t + a) + 1 by ring, pow_succ]; ring
    · rw [mg, ite_eq_right h, ite_eq_right (hb _ (by omega)), prI_succ n _ _ (by omega), WSI_succ n _ _ _ (by omega)]
      have e : cs p (sg i si b t) = cs p (sg i si b a * (-1) ^ (t + 1 + 1 + a)) := by
        have e' : (-1 : ℝ) ^ (t + a + 2) = (-1) ^ (t + a) := by rw [pow_add]; norm_num
        rw [h1, show t + 1 + 1 + a = (t + a) + 2 by ring, e']
      rw [e, sub_zero]
      linear_combination (1 + n (t + 1)) * h2

/-- the step weights as X + Y p -/
theorem cs_split (L a : ℕ) (s : ℝ) (hs : s * (-1) ^ (L - 1 + a) = 1) (p : ℝ) (j : ℕ) :
    cs p (s * (-1) ^ (j + 1 + a)) = (if j % 2 = (L - 1) % 2 then 1 else 0) + p * (if j % 2 = (L - 1) % 2 then 0 else 1) := by
  have h2 : ((-1 : ℝ) ^ (L - 1 + a)) * (-1) ^ (L - 1 + a) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h3 : s = (-1) ^ (L - 1 + a) := by linear_combination (-1 : ℝ) ^ (L - 1 + a) * hs - s * h2
  have h4 : s * (-1) ^ (j + 1 + a) = (-1) ^ (L - 1 + j + 1) := by
    rw [h3, ← pow_add, show L - 1 + a + (j + 1 + a) = (L - 1 + j + 1) + 2 * a by ring, pow_add, pow_mul]; norm_num
  rw [h4]
  by_cases h : j % 2 = (L - 1) % 2
  · rw [Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)]; simp [cs, h]
  · rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega)]; simp [cs, h]

theorem WSI_split (L a : ℕ) (s : ℝ) (hs : s * (-1) ^ (L - 1 + a) = 1) (p : ℝ) (u v : ℕ) :
    WSI n (fun j => n j * cs p (s * (-1) ^ (j + 1 + a))) u v = WSI n (fun j => if j % 2 = (L - 1) % 2 then n j else 0) u v +
      p * WSI n (fun j => if j % 2 = (L - 1) % 2 then 0 else n j) u v := by
  rw [← WSI_smul, ← WSI_add]
  unfold WSI
  refine Finset.sum_congr rfl (fun j _ => ?_)
  beta_reduce
  rw [cs_split L a s hs]; split_ifs <;> ring

theorem WSI_tot (L u v : ℕ) (h : u ≤ v) : WSI n (fun j => if j % 2 = (L - 1) % 2 then n j else 0) u v +
      WSI n (fun j => if j % 2 = (L - 1) % 2 then 0 else n j) u v = prI n u v - 1 := by
  rw [← WSI_add, prI_telescope n u v h]
  have : (fun j => (if j % 2 = (L - 1) % 2 then n j else 0) + (if j % 2 = (L - 1) % 2 then 0 else n j)) = n := by
    ext j; split_ifs <;> ring
  rw [this]; ring
end

/-! ### the four constructions -/

section
variable (L : ℕ) (n : ℕ → ℕ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : 0 < W)

/-- a state with every loading < 1/W and the wrong sign -/
def Wrong (L : ℕ) (n : ℕ → ℕ) (W : ℝ) : Prop :=
  ∃ (k : Reaction (L + 1) n → ℝ) (x : Species (L + 1) n → ℝ), (net (L + 1) n).PosSteadyState k x ∧ x ∈ Om (L + 1) n W ∧
    (-1 : ℝ) ^ (net (L + 1) n).rank * er ((net (L + 1) n).jac k x) (net (L + 1) n).rank < 0

/-- the last step: M = mg (L-1), the enzyme above is positive or negative -/
theorem last_step (N : ℕ → ℝ) (i : ℕ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b] (p : ℝ) (hL : 2 ≤ L) (hb : ¬ b L) :
    sg i si b L = (if L = i then si else -sg i si b (L - 1)) ∧
      mg N i si b p 0 L = (if L = i then 0 else mg N i si b p 0 (L - 1)) + N L * (mg N i si b p 0 (L - 1) + cs p (sg i si b (L - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  constructor
  · rw [sg, ite_eq_right hb]; rfl
  · rw [mg, ite_eq_right hb, sub_zero]; rfl

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the forms Q_i, i ≤ L - 1** -/
theorem wrong_mid (hL : 2 ≤ L) (i : ℕ) (hi : i < L) (h : W < Wstar (beta (fun u => (n u : ℝ)) L i) (delta (fun u => (n u : ℝ)) L i)) : Wrong L n W := by
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨hbeta, hdelta⟩ := EL.Env.mid_XY N l i (by omega)
  obtain ⟨hX, hY⟩ := EL.Env.XY_nonneg N l hN1 i (by omega)
  have hNL := hN1 (l + 1)
  have hq := neg_of_lt _ _ W ((EL.Env.delta_le N l hN1 (by omega)).1 i (by omega)) (by rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  set X := EL.Env.Xr N l i with hXdef
  set Y := EL.Env.Yr N l i with hYdef
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y ((1 + N (l + 1)) * X) ((1 + N (l + 1)) * Y + N (l + 1)) hX (by positivity) (fun _ => by nlinarith)
  let si : ℝ := (-1) ^ ((l + 1) - 1 + i)
  have hsi : si = 1 ∨ si = -1 := neg_one_pow_eq_or ℝ _
  have hb : ∀ t, 1 ≤ t → ¬ t = 0 := fun t h => by omega
  obtain ⟨r1, r2⟩ := at_root N si (fun t => t = 0) i hb p
  obtain ⟨q1, q2⟩ := post N si (fun t => t = 0) i i (fun t h => by omega) p ((l + 1) - 1) (by omega) (fun u h1 h2 => by omega)
  have hss : si * (-1) ^ ((l + 1) - 1 + i) = 1 := by simp only [si]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [r1, hss] at q1
  rw [r1, r2, show l + 1 - 1 + 1 = l + 1 by omega, WSI_split N (l + 1) i si hss] at q2
  have q3 : mg N i si (fun t => t = 0) p 0 ((l + 1) - 1) = X + Y * p := by rw [q2]; rw [hXdef, hYdef]; unfold EL.Env.Xr EL.Env.Yr EL.Env.S1 EL.Env.S2 EL.Env.Rr; simp only [Nat.add_sub_cancel]; ring
  obtain ⟨l1, l2⟩ := last_step (l + 1) N i si (fun t => t = 0) p hL (by omega)
  rw [ite_eq_right (show ¬ (l + 1) = i by omega), q1] at l1
  rw [ite_eq_right (show ¬ (l + 1) = i by omega), q1, q3] at l2
  refine chain_unsafe (l + 1) hL n hn W p hW hp i hi.le si hsi (fun t => t = 0) rfl (fun t h => by omega) l1 ?_ ((l + 1) - 1) (by omega) q1 ?_
  · rw [l2]; simp only [cs]; norm_num; linarith
  · rw [q3]; exact p1

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the form Q_L for odd T** -/
theorem wrong_odd (hL : 2 ≤ L) (hpar : L % 2 = 0) (h : W < Wstar (betaLast (fun u => (n u : ℝ)) L) (deltaLast (fun u => (n u : ℝ)) L)) : Wrong L n W := by
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  obtain ⟨hbeta, hdelta⟩ := EL.Env.last_XY N m (by omega) hpar
  have hd := d_nonneg N hN1 (m + 1)
  have hc := (cd_bounds N hN1 (m + 1)).1
  have hNL := hN1 (m + 1)
  let X := Pi N (m + 1) + d N (m + 1)
  let Y := c N (m + 1) - 1
  have hPi : Pi N (m + 1) = c N (m + 1) + d N (m + 1) := by unfold c; ring
  have hX : 0 < X := by simp only [X, hPi]; linarith
  have hY : 0 ≤ Y := by simp only [Y]; linarith
  have hq := neg_of_lt _ _ W ((EL.Env.delta_le N m hN1 (by omega)).2.1 hpar) (by rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y (N (m + 1) * X) (N (m + 1) * (Y + 1)) hX (by positivity) (fun _ => by simp only [X, Y]; nlinarith)
  obtain ⟨q1, q2⟩ := pre N (-1) (fun t => t = 0) (m + 1) (fun t h => by omega) p m (by omega)
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_neg] at q1
  rw [q1] at q2
  obtain ⟨l1, l2⟩ := last_step (m + 1) N (m + 1) (-1) (fun t => t = 0) p hL (by omega)
  rw [ite_eq_left rfl] at l1 l2
  rw [show m + 1 - 1 = m from rfl, q1, q2] at l2
  have e1 : cs p 1 = p := by simp [cs]
  rw [e1] at q2
  refine chain_unsafe (m + 1) hL n hn W p hW hp (m + 1) le_rfl (-1) (Or.inr rfl) (fun t => t = 0) rfl (fun t h => by omega) l1 ?_ m (by omega) q1 ?_
  · rw [l2]; simp only [X, Y] at p2; linarith
  · simp only [X, Y] at p1; linarith

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the main form for even T** -/
theorem wrong_main (m : ℕ) (hL : L = m + 3) (hpar : m % 2 = 0) (h : W < Wstar (betaMain (fun u => (n u : ℝ)) L) (deltaMain (fun u => (n u : ℝ)) L)) : Wrong L n W := by
  subst hL
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  have ev0 : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow (Nat.even_iff.2 hpar)
  have ev1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, ev0]; ring
  have ev2 : (-1 : ℝ) ^ (m + 2) = 1 := by rw [pow_succ, ev1]; ring
  have c3 : c N (m + 3) = (N (m + 2) + 1) * c N (m + 2) - 1 := by rw [c_succ, ev2]
  have d3 : d N (m + 3) = (N (m + 2) + 1) * d N (m + 2) + 1 := by
    rw [show d N (m + 3) = (N (m + 2) + 1) * d N (m + 2) + (-1) ^ (m + 2) from rfl, ev2]
  have hPi : ∀ k, Pi N k = c N k + d N k := fun k => by unfold c; ring
  have hd := d_nonneg N hN1 (m + 2)
  have hc := (cd_bounds N hN1 (m + 2)).1
  have hNL := hN1 (m + 3); have hN' := hN1 (m + 2)
  let X := Pi N (m + 2) + d N (m + 2)
  let Y := c N (m + 2) - 1
  have hX : 0 < X := by simp only [X, hPi]; linarith
  have hY : 0 ≤ Y := by simp only [Y]; linarith
  have hXY := EL.Env.main_XY N (m + 2) (by omega) (by omega)
  have hbeta : betaMain N (m + 3) = Y + N (m + 3) * ((N (m + 2) + 1) * X + 1) := hXY.1
  have hdelta : betaMain N (m + 3) - deltaMain N (m + 3) = N (m + 3) * (N (m + 2) * X - Y) := hXY.2
  have hq := neg_of_lt _ _ W ((EL.Env.delta_le N (m + 2) hN1 (by omega)).2.2 (by omega)).1 (by
    show 0 ≤ betaMain N (m + 3)
    rw [hbeta]; positivity) hW h
  rw [hdelta, hbeta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y (N (m + 3) * ((N (m + 2) + 1) * X + 1)) (N (m + 3) * ((N (m + 2) + 1) * Y + N (m + 2))) hX (by positivity) (fun _ => by nlinarith)
  obtain ⟨q1, q2⟩ := pre N (-1) (fun t => t = 0) (m + 3) (fun t h => by omega) p (m + 1) (by omega)
  obtain ⟨r1, r2⟩ := pre N (-1) (fun t => t = 0) (m + 3) (fun t h => by omega) p (m + 2) (by omega)
  rw [ev1, neg_neg] at q1
  rw [ev2] at r1
  rw [q1] at q2
  obtain ⟨l1, l2⟩ := last_step (m + 3) N (m + 3) (-1) (fun t => t = 0) p (by omega) (by omega)
  rw [ite_eq_left rfl] at l1 l2
  rw [show m + 3 - 1 = m + 2 from rfl, r2] at l2
  have e1 : cs p 1 = p := by simp [cs]
  rw [e1] at q2
  refine chain_unsafe (m + 3) (by omega) n hn W p hW hp (m + 3) le_rfl (-1) (Or.inr rfl) (fun t => t = 0) rfl (fun t h => by omega) l1 ?_ (m + 1) (by omega) q1 ?_
  · rw [l2, show m + 2 + 1 = m + 3 from rfl, hPi, c3, d3]; simp only [X, Y, hPi] at p2; linarith
  · have q2' : mg N (m + 3) (-1) (fun t => t = 0) p 0 (m + 1) + p = Pi N (m + 2) + d N (m + 2) + c N (m + 2) * p := q2
    simp only [X, Y] at p1; linarith

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the additional form for even T**: K is the enzyme of the chain on tier 1 as well -/
theorem wrong_extra (m : ℕ) (hL : L = m + 3) (hpar : m % 2 = 0) (h : W < Wstar (betaExtra (fun u => (n u : ℝ)) L) (deltaExtra (fun u => (n u : ℝ)) L)) : Wrong L n W := by
  subst hL
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  obtain ⟨hbeta, hdelta⟩ := EL.Env.extra_XY N (m + 2) (by omega) (by omega)
  obtain ⟨hX', hY⟩ := EL.Env.XY_nonneg N (m + 2) hN1 1 (by omega)
  have hR := (EL.Env.S_facts N (m + 2) hN1 1 (by omega)).2.2.2.1
  have hNL := hN1 (m + 3)
  let X := EL.Env.Xr N (m + 2) 1 + EL.Env.Rr N (m + 2) 1
  let Y := EL.Env.Yr N (m + 2) 1
  have hX : 0 < X := by simp only [X]; linarith
  change 0 ≤ Y at hY
  have hbeta : betaExtra N (m + 3) = Y + N (m + 3) * X := hbeta
  have hdelta : deltaExtra N (m + 3) = Y := hdelta
  have hq := neg_of_lt _ _ W ((EL.Env.delta_le N (m + 2) hN1 (by omega)).2.2 (by omega)).2 (by
    show 0 ≤ betaExtra N (m + 3)
    rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y (N (m + 3) * X) (N (m + 3) * (Y + 1)) hX (by positivity) (fun _ => by nlinarith)
  have hs1 : sg (m + 3) (-1) (fun t => t ≤ 1) 1 = -1 := by simp [sg]
  have hm1 : mg N (m + 3) (-1) (fun t => t ≤ 1) p 0 1 = 1 + N 1 * (N 0 + 2) + N 0 * N 1 * p := by
    simp [mg, sg, cs]; norm_num; ring
  obtain ⟨q1, q2⟩ := post N (-1) (fun t => t ≤ 1) (m + 3) 1 (fun t h => by omega) p (m + 2) (by omega) (fun u h1 h2 => by omega)
  have hss : (-1 : ℝ) * (-1) ^ (m + 3 - 1 + 1) = 1 := by
    rw [show m + 3 - 1 + 1 = m + 3 from rfl, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; norm_num
  rw [hs1] at q1
  rw [show (-1 : ℝ) * (-1) ^ (m + 2 + 1) = 1 from hss] at q1
  rw [hs1, hm1, show m + 2 + 1 = m + 3 from rfl, WSI_split N (m + 3) 1 (-1) hss] at q2
  have q3 : mg N (m + 3) (-1) (fun t => t ≤ 1) p 0 (m + 2) = X + Y * p := by
    have p1 : Pi N 1 = N 0 + 1 := by simp [Pi, prI]
    have d1 : d N 1 = 1 := by simp [d]
    rw [q2]; simp only [X, Y]; unfold EL.Env.Xr EL.Env.Yr EL.Env.S1 EL.Env.S2 EL.Env.Rr c
    rw [p1, d1, show m + 3 - 1 = m + 2 from rfl]; ring
  obtain ⟨l1, l2⟩ := last_step (m + 3) N (m + 3) (-1) (fun t => t ≤ 1) p (by omega) (by omega)
  rw [ite_eq_left rfl] at l1 l2
  rw [show m + 3 - 1 = m + 2 from rfl, q1, q3] at l2
  have e1 : cs p 1 = p := by simp [cs]
  rw [e1] at l2
  refine chain_unsafe (m + 3) (by omega) n hn W p hW hp (m + 3) le_rfl (-1) (Or.inr rfl) (fun t => t ≤ 1) (by norm_num) (fun t h => by omega) l1 ?_ (m + 2) (by omega) q1 ?_
  · rw [l2]; linarith
  · rw [q3]; exact p1

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **below W\* the sign can be wrong** -/
theorem wrong_all (hL : 2 ≤ L) (h : W < Wst (L + 1) n) : Wrong L n W := by
  by_cases hT : Odd (L + 1)
  · rw [Wst_odd _ _ hT, Nat.add_sub_cancel] at h
    unfold WstarOdd at h
    by_contra hcon
    refine absurd h (not_lt.2 (WstarL_le _ _ W (fun f hf => ?_)))
    rcases List.mem_cons.1 hf with rfl | hf
    · exact not_lt.1 (fun h' => hcon (wrong_odd L n hn W hW hL (by rw [Nat.odd_iff] at hT; omega) h'))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      exact not_lt.1 (fun h' => hcon (wrong_mid L n hn W hW hL i (by simpa using hi) h'))
  · rw [Wst_even _ _ hT, Nat.add_sub_cancel] at h
    unfold WstarEven at h
    rw [Nat.odd_iff] at hT
    by_contra hcon
    refine absurd h (not_lt.2 (WstarL_le _ _ W (fun f hf => ?_)))
    rcases List.mem_cons.1 hf with rfl | hf
    · exact not_lt.1 (fun h' => hcon (wrong_main L n hn W hW (L - 3) (by omega) (by omega) h'))
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact not_lt.1 (fun h' => hcon (wrong_extra L n hn W hW (L - 3) (by omega) (by omega) h'))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
        exact not_lt.1 (fun h' => hcon (wrong_mid L n hn W hW hL i (by simpa using hi) h'))
end

/-- **Theorem S54, written out**: for every λ > 1/W* some state with all loadings ≤ λ has the wrong sign -/
theorem S54_net (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) (lam : ℝ) (hlam : 1 / Wst T n < lam) :
    ∃ (k : Reaction T n → ℝ) (x : Species T n → ℝ), (net T n).PosSteadyState k x ∧
      (∀ E ∈ enzymes T n, loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ lam) ∧
      (-1 : ℝ) ^ (net T n).rank * er ((net T n).jac k x) (net T n).rank < 0 := by
  obtain ⟨L, rfl⟩ : ∃ L, T = L + 1 := ⟨T - 1, by omega⟩
  have hW0 : 0 < Wst (L + 1) n := by
    have h1 := Wst_ge (L + 1) n hT hn
    have h2 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
    linarith
  have hl : 0 < lam := (one_div_pos.2 hW0).trans hlam
  obtain ⟨W, w1, w2⟩ := exists_between ((one_div_lt hW0 hl).1 hlam)
  have hW : 0 < W := (one_div_pos.2 hl).trans w1
  obtain ⟨k, x, h1, h2, h3⟩ := wrong_all L n hn W hW (by omega) w2
  refine ⟨k, x, h1, fun E hE => ?_, h3⟩
  have a := h2.2 E hE
  have b : 0 ≤ ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x s := Finset.sum_nonneg (fun s _ => (h2.1 s).le)
  unfold loading
  rw [div_le_iff₀ (h2.1 E)]
  have c1 : 1 < W * lam := by rw [div_lt_iff₀ hl] at w1; exact w1
  nlinarith [mul_le_mul_of_nonneg_left a.le hl.le, mul_le_mul_of_nonneg_right c1.le b]
end EL.Sharp

namespace EL.Cascade
open EL.Network
/-- **Theorem S54 for the cascade network** -/
theorem S54 : S54Statement cascade := fun T n hT hn lam hlam => EL.Sharp.S54_net T n hT hn lam hlam
/-- **Theorem 25 for the cascade network**: λ* = 1/W* -/
theorem Theorem25 : Theorem25Statement cascade := ⟨S151, S54⟩
end EL.Cascade
