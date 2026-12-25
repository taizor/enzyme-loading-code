/-
  Phase 44: **the law equations of a cascade at W ≥ W* have only the zero solution** (`cascade_kernel`), for data given by
  functions on ℕ (tier t, form k, rung i, route r), without the network.  Routes: 0 = the top form of the tier above, 1 = K,
  2 = P.  z is the relative tangent vector; the hypotheses are the balances of the rungs (steps in the hexagon), the
  complexes (between the two forms of the rung), the loadings (≤ 1/W) and the conservation laws.
-/
import EnzymeLoadingLean.ChainPos

set_option Elab.async false

namespace EL.Mn
open Finset EL EL.LGen EL.TierLink EL.Hull EL.Cone EL.S58 EL.Words EL.GenRed EL.Path EL.Safe

/-- a linear form on (a_{t-1}, a_t, zK, zP) -/
def ev (Y f : ℕ → ℝ) : ℝ := f 0 * Y 0 + f 1 * Y 1 + f 2 * Y 2 + f 3 * Y 3
def Yv (u a zK zP : ℝ) (b : ℕ) : ℝ := if b = 0 then u else if b = 1 then a else if b = 2 then zK else zP

/-- the contribution of a species to row i, applied to Y -/
noncomputable def con {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ) (Y : ℕ → ℝ) (i : ℕ) (q : Sp β) : ℝ :=
  q.2.2 * ((ocol typ q.1 (pos q.2.1) kap).map (fun c => W ^ c.2.2 * (c.1 i * ev Y c.2.1))).sum

theorem ev_spA {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ) (Y : ℕ → ℝ) (i : ℕ) (Qs : List (Sp β)) :
    ev Y (spA typ pos kap W Qs i) = (Qs.map (con typ pos kap W Y i)).sum := by
  have h1 : ∀ (l : List RCol), (l.map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 0))).sum * Y 0 + (l.map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 1))).sum * Y 1 +
      (l.map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 2))).sum * Y 2 + (l.map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 3))).sum * Y 3 =
      (l.map (fun c => W ^ c.2.2 * (c.1 i * ev Y c.2.1))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; unfold ev; ring
  induction Qs with
  | nil => simp [spA, ev]
  | cons q Qs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, con, ← h1]
    simp only [ev, spA, List.map_cons, List.sum_cons]; ring

theorem ev_dl (Y : ℕ → ℝ) (r : ℕ) (hr : r < 4) : ev Y (dl r) = Y r := by interval_cases r <;> simp [ev, dl]

/-- a form: its own law, its z -/
theorem con_form {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ) (Y : ℕ → ℝ) (i : ℕ) (b : β) (w : ℝ) :
    con typ pos kap W Y i (0, b, w) = w * (dl 1 i * ev Y (formV typ (pos b) kap)) := by simp [con, ocol]
/-- a complex: its two laws, z_C = z(position) + z_E, and W times its enzyme -/
theorem con_cpx {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ) (Y : ℕ → ℝ) (i k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) (b : β) (w : ℝ) :
    con typ pos kap W Y i (k, b, w) =
      w * ((dl 1 i + dl (route typ k) i) * (ev Y (formV typ (pos b) kap) + Y (route typ k)) + W * (dl (route typ k) i * Y (route typ k))) := by
  have hr : route typ k < 4 := by unfold route; split_ifs <;> norm_num
  have h : ev Y (fun b' => formV typ (pos b) kap b' + dl (route typ k) b') = ev Y (formV typ (pos b) kap) + Y (route typ k) := by
    rw [← ev_dl Y _ hr]; unfold ev; ring
  simp only [con, ocol]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, ev_dl Y _ hr]; ring
theorem con_uK {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ) (Y : ℕ → ℝ) (i : ℕ) (b : β) (w : ℝ) :
    con typ pos kap W Y i (4, b, w) = w * (dl 2 i * Y 2) := by simp [con, ocol, ev_dl]
theorem con_uP {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ) (Y : ℕ → ℝ) (i : ℕ) (b : β) (w : ℝ) :
    con typ pos kap W Y i (5, b, w) = w * (dl 3 i * Y 3) := by simp [con, ocol, ev_dl]

theorem tri_conv {s : ℝ} {p q : Row} (hp : tri s p) (hq : tri s q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : tri s ((1 - θ) • p + θ • q) := by
  obtain ⟨a1, a2, a3⟩ := hp; obtain ⟨b1, b2, b3⟩ := hq
  have h1' : 0 ≤ 1 - θ := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · positivity
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left a3 h1', mul_le_mul_of_nonneg_left b3 h0]

/-- the forms of a tier lie in one translate of n Δ₁ -/
theorem forms_tri (n : ℕ) (v : ℕ → Row) (hv : ∀ i, hex (v i)) : ∃ c, ∀ k ≤ n, tri n (EL.Hull.pos v k + c) := by
  obtain ⟨c, hc⟩ := realizable_in_hull n (positions n v (fun _ => 0)) ⟨v, fun _ => 0, hv, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact ⟨c, fun k hk => hc.1 ⟨k, by omega⟩⟩

theorem sum_finRange {n : ℕ} (f : ℕ → ℝ) : ((List.finRange n).map (fun i => f i.val)).sum = ∑ i ∈ range n, f i := by
  rw [Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map]

/-! ### the cascade -/

section
variable (L : ℕ) (hL : 1 ≤ L) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hWpos : 0 < W)
  (hsafe : ∀ w, Valid true (L + 1) w → 0 ≤ val true (L + 1) N W w) (hW0 : ∀ c < L + 1, 2 * (N c : ℝ) - 1 ≤ W)
  (xF : ℕ → ℕ → ℝ) (xC : ℕ → ℕ → ℕ → ℝ) (xK xP : ℝ) (zF : ℕ → ℕ → ℝ) (zC : ℕ → ℕ → ℕ → ℝ) (zK zP : ℝ)

/-- the z of the enzyme of route r on tier t -/
def zE (N : ℕ → ℕ) (zF : ℕ → ℕ → ℝ) (zK zP : ℝ) (t r : ℕ) : ℝ := if r = 0 then zF (t - 1) (N (t - 1)) else if r = 1 then zK else zP

variable (hxF : ∀ t ≤ L, ∀ k ≤ N t, 0 < xF t k) (hxC : ∀ t ≤ L, ∀ i < N t, ∀ r < 3, 0 < xC t i r)
  (hstep : ∀ t ≤ L, ∀ i < N t, ∃ v : Row, hex v ∧ zF t (i + 1) - zF t i =
    if t = 0 then v.1 * (zK - zP) else v.1 * (zF (t - 1) (N (t - 1)) - zP) + v.2 * (zK - zP))
  (hcpx : ∀ t ≤ L, ∀ i < N t, ∀ r < 3, (t = 0 → r ≠ 0) → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    zC t i r = (1 - θ) * zF t i + θ * zF t (i + 1) + zE N zF zK zP t r)
  (hlU : ∀ t < L, W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 ≤ xF t (N t))
  (hlK : W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1 ≤ xK)
  (hlP : W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2 ≤ xP)
  (hT : ∀ t ≤ L, ∑ k ∈ range (N t + 1), xF t k * zF t k + ∑ i ∈ range (N t), ((if t = 0 then 0 else xC t i 0 * zC t i 0) + xC t i 1 * zC t i 1 + xC t i 2 * zC t i 2) +
    (if t = L then 0 else ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * zC (t + 1) i 0) = 0)
  (hK : xK * zK + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1 * zC t i 1 = 0)
  (hP : xP * zP + ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2 * zC t i 2 = 0)

include hL hN hWpos hsafe hW0 hxF hxC hstep hcpx hlU hlK hlP hT hK hP in
/-- **the kernel of a cascade is zero** -/
theorem cascade_kernel : zK = 0 ∧ zP = 0 ∧ (∀ t ≤ L, ∀ k ≤ N t, zF t k = 0) ∧
    ∀ t ≤ L, ∀ i < N t, ∀ r < 3, (t = 0 → r ≠ 0) → zC t i r = 0 := by
  obtain ⟨t0, tL, tm⟩ := tt_vals L hL
  -- the steps and the parameters of the complexes
  have hs : ∀ t i, ∃ v : Row, hex v ∧ (t ≤ L → i < N t → zF t (i + 1) - zF t i =
      if t = 0 then v.1 * (zK - zP) else v.1 * (zF (t - 1) (N (t - 1)) - zP) + v.2 * (zK - zP)) := by
    intro t i
    by_cases h : t ≤ L ∧ i < N t
    · obtain ⟨v, h1, h2⟩ := hstep t h.1 i h.2; exact ⟨v, h1, fun _ _ => h2⟩
    · exact ⟨0, by simp [hex], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose v hv hstep' using hs
  have hc : ∀ t i r, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (t ≤ L → i < N t → r < 3 → (t = 0 → r ≠ 0) →
      zC t i r = (1 - θ) * zF t i + θ * zF t (i + 1) + zE N zF zK zP t r) := by
    intro t i r
    by_cases h : t ≤ L ∧ i < N t ∧ r < 3 ∧ (t = 0 → r ≠ 0)
    · obtain ⟨θ, h1, h2, h3⟩ := hcpx t h.1 i h.2.1 r h.2.2.1 h.2.2.2; exact ⟨θ, h1, h2, fun _ _ _ _ => h3⟩
    · exact ⟨0, le_rfl, zero_le_one, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose θ hθ0 hθ1 hcpx' using hc
  have hC : ∀ t, ∃ c, ∀ k ≤ N t, tri (N t) (EL.Hull.pos (v t) k + c) := fun t => forms_tri (N t) (v t) (hv t)
  choose C hC using hC
  -- the species of the tiers
  let Pk : ℕ → Row := fun t => if t = L then 0 else EL.Hull.pos (v t) (N t)
  let pf : ∀ t, Fin (N t + 1) → HP (N t) (C t) := fun t k => ⟨EL.Hull.pos (v t) k, hC t k (by omega)⟩
  let pc : ∀ t, ℕ → Fin (N t) → HP (N t) (C t) := fun t r i =>
    ⟨(1 - θ t i r) • EL.Hull.pos (v t) i + θ t i r • EL.Hull.pos (v t) (i + 1), by
      have h := tri_conv (hC t i (by omega)) (hC t (i + 1) (by omega)) (θ t i r) (hθ0 _ _ _) (hθ1 _ _ _)
      have e : (1 - θ t i r) • EL.Hull.pos (v t) i + θ t i r • EL.Hull.pos (v t) (i + 1) + C t =
          (1 - θ t i r) • (EL.Hull.pos (v t) i + C t) + θ t i r • (EL.Hull.pos (v t) (i + 1) + C t) := by
        ext <;> simp <;> ring
      rw [e]; exact h⟩
  let wF : ℕ → ℕ → ℝ := fun t k => if t ≠ L ∧ k = N t then xF t k - W * ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 else xF t k
  let uK : ℝ := xK - W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 1
  let uP : ℝ := xP - W * ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), xC t i 2
  let Qs : ∀ t, List (Sp (HP (N t) (C t))) := fun t =>
    (if t = 0 then [] else (List.finRange (N t)).map (fun i => (1, pc t 0 i, xC t i 0))) ++
    ((List.finRange (N t)).map (fun i => (if t = 0 then 1 else 2, pc t 1 i, xC t i 1)) ++
    ((List.finRange (N t)).map (fun i => (3, pc t 2 i, xC t i 2)) ++
    ((List.finRange (N t + 1)).map (fun k => (0, pf t k, wF t k)) ++
    (if t = 0 then [(4, HP.o _ _, uK), (5, HP.o _ _, uP)] else []))))
  let a : ℕ → ℝ := fun t => if t = L then zF L 0 + zF (L - 1) (N (L - 1)) else zF t (N t)
  have htri0 : ∀ c, (0 : Row) + c = c := fun c => zero_add c
  have hKOK : ∀ c ≤ L, KOK (tierType true (L + 1) c) (N c) (C c) (Pk c) := by
    intro c hc
    rcases Nat.lt_or_ge c L with h | h
    · have : tierType true (L + 1) c ≠ 2 := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, t0]; norm_num
        · rw [tm c h0 h]; norm_num
      unfold KOK; rw [ite_eq_right this]; simp only [Pk]; rw [ite_eq_right (by omega)]; exact hC c _ le_rfl
    · obtain rfl : c = L := by omega
      unfold KOK; rw [ite_eq_left tL]; simp [Pk]
  have hkinds : ∀ c ≤ L, ∀ q ∈ Qs c, q.1 ∈ kindsOf (tierType true (L + 1) c) := by
    intro c hc q hq
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; rw [t0]
      simp only [Qs, ite_true, List.nil_append, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl <;> simp [kindsOf]
    · have h2 : tierType true (L + 1) c = 1 ∨ tierType true (L + 1) c = 2 := by
        rcases Nat.lt_or_ge c L with h | h
        · exact Or.inl (tm c h0 h)
        · obtain rfl : c = L := by omega
          exact Or.inr tL
      have hne : c ≠ 0 := by omega
      simp only [Qs, hne, ite_false, List.append_nil, List.mem_append, List.mem_map] at hq
      rcases h2 with h2 | h2 <;> rw [h2] <;> rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [kindsOf]
  have hwF : ∀ t ≤ L, ∀ k ≤ N t, 0 ≤ wF t k := by
    intro t ht k hk; simp only [wF]; split_ifs with h
    · rw [h.2]; have := hlU t (by omega); linarith
    · exact (hxF t ht k hk).le
  have hweights : ∀ c ≤ L, ∀ q ∈ Qs c, 0 ≤ q.2.2 := by
    intro c hc q hq
    have huK : 0 ≤ uK := sub_nonneg.2 hlK
    have huP : 0 ≤ uP := sub_nonneg.2 hlP
    simp only [Qs, List.mem_append, List.mem_map] at hq
    rcases hq with hq | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | hq
    · split_ifs at hq
      · simp at hq
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq; exact (hxC c hc i i.2 0 (by norm_num)).le
    · exact (hxC c hc i i.2 1 (by norm_num)).le
    · exact (hxC c hc i i.2 2 (by norm_num)).le
    · exact hwF c hc i (by omega)
    · split_ifs at hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact huK
        · exact huP
      · simp at hq
  have hform : ∀ c ≤ L, ∃ q ∈ Qs c, q.1 = 0 ∧ 0 < q.2.2 := by
    intro c hc
    refine ⟨(0, pf c 0, wF c 0), ?_, rfl, ?_⟩
    · simp only [Qs, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, List.mem_finRange _, rfl⟩)))
    · have := hN c
      simp only [wF]; rw [ite_eq_right (by omega)]; exact hxF c hc 0 (by omega)
  have hfirst : ∃ q q', [(q, 2), (q', 1)] ∈ sels (Qs 0) ∧ q.1 = 1 ∧ q'.1 = 3 ∧ 0 < q.2.2 ∧ 0 < q'.2.2 := by
    let i0 : Fin (N 0) := ⟨0, hN 0⟩
    refine ⟨(1, pc 0 1 i0, xC 0 0 1), (3, pc 0 2 i0, xC 0 0 2), ?_, rfl, rfl, hxC 0 (by omega) 0 (hN 0) 1 (by norm_num),
      hxC 0 (by omega) 0 (hN 0) 2 (by norm_num)⟩
    simp only [Qs, ite_true, List.nil_append]
    refine sels_two _ _ _ _ (List.mem_map.2 ⟨i0, List.mem_finRange _, rfl⟩) ?_ rfl
    exact List.mem_append_left _ (List.mem_map.2 ⟨i0, List.mem_finRange _, rfl⟩)
  -- z along the forms
  have hz : ∀ t ≤ L, ∀ k ≤ N t, zF t k = zF t 0 + if t = 0 then (EL.Hull.pos (v t) k).1 * (zK - zP) else
      (EL.Hull.pos (v t) k).1 * (zF (t - 1) (N (t - 1)) - zP) + (EL.Hull.pos (v t) k).2 * (zK - zP) := by
    intro t ht k
    induction k with
    | zero => intro _; simp [EL.Hull.pos]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega); have h2 := hstep' t k ht (by omega)
      have e : EL.Hull.pos (v t) (k + 1) = EL.Hull.pos (v t) k + v t k := by simp [EL.Hull.pos, Finset.sum_range_succ]
      rw [e]; simp only [Prod.fst_add, Prod.snd_add]
      split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2
  let Y : ℕ → ℕ → ℝ := fun t => Yv (a (t - 1)) (a t) zK zP
  have hup : ∀ t, 1 ≤ t → t ≤ L → a (t - 1) = zF (t - 1) (N (t - 1)) := by
    intro t h1 h2; simp only [a]; rw [ite_eq_right (by omega)]
  -- the affine function of the position
  have hev : ∀ t ≤ L, ∀ p : Row, ev (Y t) (formV (tierType true (L + 1) t) p (Pk t)) = zF t 0 + if t = 0 then p.1 * (zK - zP) else
      p.1 * (zF (t - 1) (N (t - 1)) - zP) + p.2 * (zK - zP) := by
    intro t ht p
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have h1 := hz 0 ht (N 0) le_rfl
      have hL0 : (0 : ℕ) ≠ L := by omega
      simp only [ite_true] at h1 ⊢
      rw [t0]
      simp [ev, formV, dl, Y, Yv, a, Pk, hL0]
      rw [h1]; ring
    · have hu := hup t h0 ht
      have hne : t ≠ 0 := by omega
      rcases Nat.lt_or_ge t L with h | h
      · have h1 := hz t ht (N t) le_rfl
        simp only [hne, ite_false] at h1 ⊢
        have hat : a t = zF t (N t) := by simp only [a]; rw [ite_eq_right (by omega)]
        rw [tm t h0 h]
        simp only [ev, formV, Y, Yv, hu, hat, Pk]
        rw [ite_eq_right (show ¬ t = L by omega)]
        simp [dl]
        rw [h1]; ring
      · obtain rfl : t = L := by omega
        have hat : a t = zF t 0 + zF (t - 1) (N (t - 1)) := by simp [a]
        rw [tL]
        simp only [hne, ite_false]
        simp only [ev, formV, Y, Yv, hu, hat]
        simp [dl]; ring
  have hevF : ∀ t ≤ L, ∀ k : Fin (N t + 1), ev (Y t) (formV (tierType true (L + 1) t) (hpos (pf t k)) (Pk t)) = zF t k := by
    intro t ht k; rw [hev t ht, hz t ht k (by omega)]; rfl
  have hevC : ∀ t ≤ L, ∀ r < 3, (t = 0 → r ≠ 0) → ∀ i : Fin (N t), ev (Y t) (formV (tierType true (L + 1) t) (hpos (pc t r i)) (Pk t)) + zE N zF zK zP t r = zC t i r := by
    intro t ht r hr hr0 i
    rw [hev t ht, hcpx' t i r ht i.2 hr hr0, hz t ht i (by omega), hz t ht (i + 1) (by omega)]
    simp only [hpos, pc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split_ifs <;> ring
  -- the rows
  have hrow : ∀ t ≤ L, ∀ j, rowv (tA L N W Pk Qs) a zK zP t j =
      (if t = 0 then 0 else ∑ i ∈ range (N t), xC t i 0 * ((dl 1 j + dl 0 j) * zC t i 0 + W * (dl 0 j * a (t - 1)))) +
      (∑ i ∈ range (N t), xC t i 1 * ((dl 1 j + dl 2 j) * zC t i 1 + W * (dl 2 j * zK)) +
      (∑ i ∈ range (N t), xC t i 2 * ((dl 1 j + dl 3 j) * zC t i 2 + W * (dl 3 j * zP)) +
      (∑ k ∈ range (N t + 1), wF t k * (dl 1 j * zF t k) +
      (if t = 0 then uK * (dl 2 j * zK) + uP * (dl 3 j * zP) else 0)))) := by
    intro t ht j
    have e : rowv (tA L N W Pk Qs) a zK zP t j = ev (Y t) (tA L N W Pk Qs t j) := by simp [rowv, ev, Y, Yv]
    have r1 : route (tierType true (L + 1) t) (if t = 0 then 1 else 2) = 2 := by
      by_cases h : t = 0
      · subst h; rw [t0]; rfl
      · simp only [h, ite_false]; unfold route; split_ifs <;> first | rfl | omega
    have r3 : route (tierType true (L + 1) t) 3 = 3 := rfl
    have r0 : t ≠ 0 → route (tierType true (L + 1) t) 1 = 0 := by
      intro h
      have : tierType true (L + 1) t ≠ 0 := by
        rcases Nat.lt_or_ge t L with h' | h'
        · rw [tm t (by omega) h']; norm_num
        · rw [show t = L by omega, tL]; norm_num
      unfold route; rw [ite_eq_right (by norm_num), ite_eq_right this]; rfl
    rw [e]; unfold tA; rw [ev_spA]
    simp only [Qs, List.map_append, List.sum_append, List.map_map]
    congr 1
    · by_cases h : t = 0
      · simp [h]
      · simp only [h, ite_false, List.map_map]
        rw [← sum_finRange]; congr 1; apply List.map_congr_left; intro i _
        simp only [Function.comp_def]
        rw [con_cpx _ _ _ _ _ _ 1 le_rfl (by norm_num), r0 h, ← hevC t ht 0 (by norm_num) (fun h' => absurd h' h) i]
        simp only [zE, ite_true, Y, Yv, hup t (by omega) ht]
    congr 1
    · rw [← sum_finRange]; congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_def]
      rw [con_cpx _ _ _ _ _ _ _ (by split_ifs <;> norm_num) (by split_ifs <;> norm_num), r1, ← hevC t ht 1 (by norm_num) (by norm_num) i]
      simp [zE, Y, Yv]
    congr 1
    · rw [← sum_finRange]; congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_def]
      rw [con_cpx _ _ _ _ _ _ _ (by norm_num) (by norm_num), r3, ← hevC t ht 2 (by norm_num) (by norm_num) i]
      simp [zE, Y, Yv]
    congr 1
    · rw [← sum_finRange]; congr 1; apply List.map_congr_left; intro k _
      simp only [Function.comp_def]
      rw [con_form, hevF t ht k]
    · by_cases h : t = 0
      · simp only [h, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, con_uK, con_uP, add_zero]
        simp [Y, Yv]
      · simp [h]
  -- the laws
  have hF1 : ∀ t < L, ∑ k ∈ range (N t + 1), wF t k * zF t k = ∑ k ∈ range (N t + 1), xF t k * zF t k -
      W * (∑ i ∈ range (N (t + 1)), xC (t + 1) i 0) * a t := by
    intro t ht
    have hat : a t = zF t (N t) := by simp only [a]; rw [ite_eq_right (by omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hat]
    have : ∑ k ∈ range (N t), wF t k * zF t k = ∑ k ∈ range (N t), xF t k * zF t k :=
      Finset.sum_congr rfl (fun k hk => by
        have := Finset.mem_range.1 hk
        simp only [wF]; rw [ite_eq_right (by omega)])
    rw [this]; simp only [wF]; rw [ite_eq_left ⟨by omega, trivial⟩]; ring
  have hFL : ∑ k ∈ range (N L + 1), wF L k * zF L k = ∑ k ∈ range (N L + 1), xF L k * zF L k :=
    Finset.sum_congr rfl (fun k _ => by simp [wF])
  have row1 : ∀ t ≤ L, rowv (tA L N W Pk Qs) a zK zP t 1 = ∑ i ∈ range (N t), ((if t = 0 then 0 else xC t i 0 * zC t i 0) + xC t i 1 * zC t i 1 + xC t i 2 * zC t i 2) +
      ∑ k ∈ range (N t + 1), wF t k * zF t k := by
    intro t ht
    rw [hrow t ht 1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    by_cases h : t = 0 <;> simp [h, dl] <;> ring
  have hU : ∀ t < L, rowv (tA L N W Pk Qs) a zK zP t 1 + rowv (tA L N W Pk Qs) a zK zP (t + 1) 0 = 0 := by
    intro t ht
    have h1 := hT t ht.le
    rw [ite_eq_right (show ¬ t = L by omega)] at h1
    rw [row1 t ht.le, hrow (t + 1) (by omega) 0, hF1 t ht]
    simp only [dl]; simp [mul_add, Finset.sum_add_distrib]
    simp only [Finset.sum_add_distrib] at h1
    have e : ∑ i ∈ range (N (t + 1)), xC (t + 1) i 0 * (W * a t) = W * (∑ i ∈ range (N (t + 1)), xC (t + 1) i 0) * a t := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have e' : ∑ i ∈ range (N t), (if t = 0 then 0 else xC t i 0 * zC t i 0) = if t = 0 then 0 else ∑ i ∈ range (N t), xC t i 0 * zC t i 0 := by
      split_ifs <;> simp
    rw [e'] at h1; rw [e]; linarith
  have hUL : rowv (tA L N W Pk Qs) a zK zP L 1 = 0 := by
    have h1 := hT L le_rfl
    rw [ite_eq_left rfl] at h1
    rw [row1 L le_rfl, hFL]; linarith
  have hsumK : ∀ (x : ℕ → ℕ → ℝ) (zc : ℕ → ℕ → ℝ) (z : ℝ), ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), x t i * (zc t i + W * z) =
      ∑ t ∈ range (L + 1), ∑ i ∈ range (N t), x t i * zc t i + W * (∑ t ∈ range (L + 1), ∑ i ∈ range (N t), x t i) * z := by
    intro x zc z
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h00 : ∀ f : ℕ → ℝ, ∑ t ∈ range (L + 1), (if t = 0 then f t else 0) = f 0 := by
    intro f; rw [Finset.sum_ite_eq' (range (L + 1)) 0 f, ite_eq_left (Finset.mem_range.2 (by omega))]
  have hK' : ∑ t ∈ range (L + 1), rowv (tA L N W Pk Qs) a zK zP t 2 = 0 := by
    have : ∀ t ∈ range (L + 1), rowv (tA L N W Pk Qs) a zK zP t 2 = ∑ i ∈ range (N t), xC t i 1 * (zC t i 1 + W * zK) + (if t = 0 then uK * zK else 0) := by
      intro t ht
      rw [hrow t (by have := Finset.mem_range.1 ht; omega) 2]
      by_cases h : t = 0 <;> simp [h, dl]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, h00 (fun _ => uK * zK), hsumK (fun t i => xC t i 1) (fun t i => zC t i 1) zK]
    simp only [uK]; linear_combination hK
  have hP' : ∑ t ∈ range (L + 1), rowv (tA L N W Pk Qs) a zK zP t 3 = 0 := by
    have : ∀ t ∈ range (L + 1), rowv (tA L N W Pk Qs) a zK zP t 3 = ∑ i ∈ range (N t), xC t i 2 * (zC t i 2 + W * zP) + (if t = 0 then uP * zP else 0) := by
      intro t ht
      rw [hrow t (by have := Finset.mem_range.1 ht; omega) 3]
      by_cases h : t = 0 <;> simp [h, dl]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, h00 (fun _ => uP * zP), hsumK (fun t i => xC t i 2) (fun t i => zC t i 2) zP]
    simp only [uP]; linear_combination hP
  have hA0 : ∀ i, tA L N W Pk Qs 0 i 0 = 0 := by
    intro i
    unfold tA; rw [t0]; unfold spA
    refine List.sum_eq_zero (fun q hq => ?_)
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    have hk := hkinds 0 (by omega) q hq'
    rw [t0] at hk
    have : ∀ c ∈ ocol 0 q.1 (hpos q.2.1) (Pk 0), c.2.1 0 = 0 := by
      intro c hc
      simp only [kindsOf, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with h | h | h | h | h | h <;> rw [h] at hc <;> simp [ocol, route] at hc <;>
        (first | (rcases hc with rfl | rfl <;> simp [formV, dl]) | (subst hc; simp [formV, dl]))
    rw [List.sum_eq_zero, mul_zero]
    intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy; rw [this c hc]; ring
  obtain ⟨z1, z2, z3⟩ := chain_inj (tA L N W Pk Qs) L hL
    (fun t ht => vec_pos0 L hL N hN W hsafe hW0 C Pk hKOK Qs hkinds hweights hform t ht)
    (ne_of_gt (vec_pos19 L hL N hN W hsafe hW0 C Pk hKOK Qs hkinds hweights hform hfirst)) a zK zP hU hUL hK' hP' hA0
  have hzU : ∀ t, 1 ≤ t → t ≤ L → zF (t - 1) (N (t - 1)) = 0 := fun t h1 h2 => by rw [← hup t h1 h2]; exact z3 _ (by omega)
  have hF0 : ∀ t ≤ L, ∀ k ≤ N t, zF t k = 0 := by
    intro t ht k hk
    have key : ∀ k ≤ N t, zF t k = zF t 0 := by
      intro k hk; rw [hz t ht k hk]
      by_cases h : t = 0
      · simp [h, z1, z2]
      · rw [ite_eq_right h, hzU t (by omega) ht, z1, z2]; ring
    have h0 : zF t 0 = 0 := by
      have h3 := z3 t ht
      rcases Nat.lt_or_ge t L with h | h
      · rw [← key _ le_rfl]; simp only [a] at h3; rwa [ite_eq_right (by omega)] at h3
      · obtain rfl : t = L := by omega
        simp only [a, ite_true] at h3; rwa [hzU t hL le_rfl, add_zero] at h3
    rw [key k hk, h0]
  refine ⟨z1, z2, hF0, fun t ht i hi r hr h0 => ?_⟩
  rw [hcpx' t i r ht hi hr h0, hF0 t ht i hi.le, hF0 t ht (i + 1) hi]
  have : zE N zF zK zP t r = 0 := by
    unfold zE; split_ifs with h
    · exact hzU t (by by_contra h'; exact h0 (by omega) h) ht
    · exact z1
    · exact z2
  rw [this]; ring
end

end EL.Mn
