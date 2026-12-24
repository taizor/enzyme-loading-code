/-
  Phase 37: the chain invariant of the U rows of level-2 prefixes (the dead words of Proposition S139).

  Reduction.  The U maps y ↦ g y + v act on the two coordinates of the ratio y = G Y₀ + w with one scalar g, and
  every letter that is not a carrier of ratio -1 or -(n + 1) is a *stop*: an X or uT letter (map in `xMaps`), a
  carrier of ratio n - 1, and also an FC (C1) letter, whose U map is an X map moved by (0, 1) ((1, 0)).  So, for every
  word, not only the dead ones (`uchain_inv`):
      -y_i ≤ Am τ t + e_i Π,   y_i ≤ Ap τ t + e_i Π,     Π = Π_{τ < s ≤ t} (n_s + 1),
  with the last stop tier τ (τ = 0: the start ratio, |Y₀,i| ≤ n₀) and e₁ = 1 (e₂ = 1) only if the stop is a C1 (FC)
  letter.  In that case the KP row at t is ± the lead of PU (KU), since a carrier only changes the sign of the KP
  lead (`KPc`).  A dead word (KP row zero at the cut) can therefore carry the shift e₂ (e₁) only if the KU (PU) lead
  is zero.  The step is the level-1 step (`x_step`, `c_step` of Phase 31) in the directions e₁, e₂, with the sided
  bounds of tier t from the level-2 invariant `SInv` (Phase 34).  No ratio of the words and no case split on alive and
  dead prefixes is needed.
-/
import EnzymeLoadingLean.S139Class
import EnzymeLoadingLean.S139DeadChain

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-! ### the shifted maps of the entries C1 and FC -/

def subA (d : LData) : LData := ⟨d.gc, d.gn, d.ac - 1, d.an, d.bc, d.bn⟩
def subB (d : LData) : LData := ⟨d.gc, d.gn, d.ac, d.an, d.bc - 1, d.bn⟩

def hintSOK : Bool := (List.range 728).all (fun i => match midHint.lookup i with
  | some q => (q.2 != 1 || decide (subA (dOf q.1) ∈ xMaps)) && (q.2 != 2 || decide (subB (dOf q.1) ∈ xMaps))
  | none => true)

theorem hintS_ok : hintSOK = true := by decide +kernel

theorem hint_S (i : Nat) (hi : i < 728) (di s : Nat) (hq : midHint.lookup i = some (di, s)) :
    (s = 1 → subA (dOf di) ∈ xMaps) ∧ (s = 2 → subB (dOf di) ∈ xMaps) := by
  have h := List.all_eq_true.1 hintS_ok i (List.mem_range.2 hi)
  rw [hq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun hs => h1.resolve_left (by simp [hs]), fun hs => h2.resolve_left (by simp [hs])⟩

theorem subA_v (d : LData) (x : ℝ) : vR d x = ((vR (subA d) x).1 + 1, (vR (subA d) x).2) ∧ gR d x = gR (subA d) x := by
  refine ⟨?_, rfl⟩; simp only [vR, subA]; push_cast; ext <;> simp; ring

theorem subB_v (d : LData) (x : ℝ) : vR d x = ((vR (subB d) x).1, (vR (subB d) x).2 + 1) ∧ gR d x = gR (subB d) x := by
  refine ⟨?_, rfl⟩; simp only [vR, subB]; push_cast; ext <;> simp; ring

/-! ### the sided bounds of a ratio in the body of tier t -/

theorem inF_bounds (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : Row) (hy : InF n t y) (u1 u2 : ℝ)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    u1 * y.1 + u2 * y.2 ≤ (XT n t - 1 + eps t) * max u1 u2 ∧
      -(u1 * y.1 + u2 * y.2) ≤ (XT n t - eps t) * max u1 u2 := by
  obtain ⟨-, -, hZ, -, -, hX⟩ := XZ_bounds n hn t
  have s1 := hy (u1, u2)
  have s2 := hy (-u1, -u2)
  simp only [ip] at s1 s2
  have f1 := FsE_pos (XT n t) (ZT n t) u1 u2 (by linarith) hu1 hu2
  have f2 := FsE_neg (XT n t) (ZT n t) u1 u2 hX hZ hu1 hu2
  unfold Fs at s1 s2
  unfold eps
  rcases Nat.even_or_odd t with he | ho
  · have hd : decide (Odd t) = false := by simp [Nat.not_odd_iff_even.2 he]
    rw [hd] at s1 s2; simp only [Bool.false_eq_true, if_false] at s1 s2
    rw [if_pos he]; constructor <;> nlinarith
  · have hd : decide (Odd t) = true := by simp [ho]
    rw [hd] at s1 s2; simp only [if_true, Prod.neg_mk, neg_neg] at s1 s2
    rw [if_neg (Nat.not_even_iff_odd.2 ho)]; constructor <;> nlinarith

/-- the coordinate bounds of a ratio in the body of tier t -/
theorem inF_coord (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : Row) (hy : InF n t y) :
    (y.1 ≤ XT n t - 1 + eps t ∧ -y.1 ≤ XT n t - eps t) ∧ (y.2 ≤ XT n t - 1 + eps t ∧ -y.2 ≤ XT n t - eps t) := by
  have h1 := inF_bounds n hn t y hy 1 0 zero_le_one le_rfl
  have h2 := inF_bounds n hn t y hy 0 1 le_rfl zero_le_one
  simp only [max_eq_left zero_le_one, max_eq_right zero_le_one, one_mul, zero_mul, add_zero, zero_add,
    mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-! ### one stop, one carrier -/

/-- an X map is a stop in both coordinates -/
theorem coord_x (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : Row) (hy : InF n t y) (d : LData) (hd : d ∈ xMaps) :
    |(vR d (n (t + 1))).1 + gR d (n (t + 1)) * y.1| ≤ sc n (t + 1) ∧
      |(vR d (n (t + 1))).2 + gR d (n (t + 1)) * y.2| ≤ sc n (t + 1) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := inF_coord n hn t y hy
  obtain ⟨-, -, -, -, -, hX⟩ := XZ_bounds n hn t
  have he := eps_bounds t
  have hsc : sc n (t + 1) = n (t + 1) * (XT n t + eps t) * 1 := by rw [sc_stop]; unfold eps; ring
  have k1 := x_step d hd (n (t + 1)) (XT n t) (eps t) 1 1 0 y.1 y.2 (hn _) hX he.1 he.2 (by simp) zero_le_one le_rfl
    (by simpa using a1) (by simpa using a2)
  have k2 := x_step d hd (n (t + 1)) (XT n t) (eps t) 1 0 1 y.1 y.2 (hn _) hX he.1 he.2 (by simp) le_rfl zero_le_one
    (by simpa using b1) (by simpa using b2)
  simp only [one_mul, zero_mul, add_zero, zero_add] at k1 k2
  rw [hsc]
  exact ⟨abs_le.2 ⟨by linarith [k1.2], k1.1⟩, abs_le.2 ⟨by linarith [k2.2], k2.1⟩⟩

/-- a carrier: a stop (ratio n - 1) or one step of the chains in both coordinates -/
theorem coord_c (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : Row) (hy : InF n t y) (d : LData) (hd : d ∈ cMaps)
    (A1 B1 A2 B2 : ℝ) (hA1 : 1 ≤ A1) (hB1 : 1 ≤ B1) (hA2 : 1 ≤ A2) (hB2 : 1 ≤ B2)
    (c1 : -y.1 ≤ A1) (c2 : y.1 ≤ B1) (c3 : -y.2 ≤ A2) (c4 : y.2 ≤ B2) :
    (|(vR d (n (t + 1))).1 + gR d (n (t + 1)) * y.1| ≤ sc n (t + 1) ∧
      |(vR d (n (t + 1))).2 + gR d (n (t + 1)) * y.2| ≤ sc n (t + 1)) ∨
    (-((vR d (n (t + 1))).1 + gR d (n (t + 1)) * y.1) ≤ (n (t + 1) + 1) * B1 + n (t + 1) ∧
      (vR d (n (t + 1))).1 + gR d (n (t + 1)) * y.1 ≤ (n (t + 1) + 1) * A1 ∧
      -((vR d (n (t + 1))).2 + gR d (n (t + 1)) * y.2) ≤ (n (t + 1) + 1) * B2 + n (t + 1) ∧
      (vR d (n (t + 1))).2 + gR d (n (t + 1)) * y.2 ≤ (n (t + 1) + 1) * A2) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := inF_coord n hn t y hy
  obtain ⟨-, -, -, -, -, hX⟩ := XZ_bounds n hn t
  have he := eps_bounds t
  have hsc : sc n (t + 1) = n (t + 1) * (XT n t + eps t) * 1 := by rw [sc_stop]; unfold eps; ring
  have k1 := c_step d hd (n (t + 1)) (XT n t) (eps t) 1 1 0 y.1 y.2 A1 B1 (hn _) hX he.1 he.2 (by simp) zero_le_one
    le_rfl hA1 hB1 (by simpa using a1) (by simpa using a2) (by simpa using c1) (by simpa using c2)
  have k2 := c_step d hd (n (t + 1)) (XT n t) (eps t) 1 0 1 y.1 y.2 A2 B2 (hn _) hX he.1 he.2 (by simp) le_rfl
    zero_le_one hA2 hB2 (by simpa using b1) (by simpa using b2) (by simpa using c3) (by simpa using c4)
  simp only [one_mul, zero_mul, add_zero, zero_add, mul_one] at k1 k2
  rcases k1 with ⟨g1, r1, r2⟩ | ⟨g1, r1, r2⟩ <;> rcases k2 with ⟨g2, s1, s2⟩ | ⟨g2, s1, s2⟩
  · left; rw [hsc, mul_one]
    exact ⟨abs_le.2 ⟨by linarith, r1⟩, abs_le.2 ⟨by linarith, s1⟩⟩
  · exact absurd g1 g2
  · exact absurd g2 g1
  · right; exact ⟨r1, r2, s1, s2⟩

/-! ### the invariant -/

/-- the chain bounds of the ratio y at the cut t with the last stop tier τ and the shifts e₁, e₂ -/
def UChain (n : ℕ → ℝ) (t τ : ℕ) (e1 e2 : ℝ) (y : Row) : Prop :=
  -y.1 ≤ Am n τ t + e1 * prI n (τ + 1) (t + 1) ∧ y.1 ≤ Ap n τ t + e1 * prI n (τ + 1) (t + 1) ∧
    -y.2 ≤ Am n τ t + e2 * prI n (τ + 1) (t + 1) ∧ y.2 ≤ Ap n τ t + e2 * prI n (τ + 1) (t + 1)

/-- a shift e₁ (e₂) leaves the KP lead equal to ± the PU (KU) lead -/
def KPc (π0 π : ℕ → ℝ) (e1 e2 : ℝ) : Prop :=
  (e1 = 0 ∨ (e1 = 1 ∧ |π 16| = |π0 13| ∧ |π 17| = |π0 14|)) ∧
    (e2 = 0 ∨ (e2 = 1 ∧ |π 16| = |π0 10| ∧ |π 17| = |π0 11|)) ∧ (e1 = 0 ∨ e2 = 0)

theorem smul_step (g G : ℝ) (Y w v : Row) : (g * G) • Y + (g • w + v) = (v.1 + g * (G • Y + w).1, v.2 + g * (G • Y + w).2) := by
  ext <;> simp <;> ring

theorem KPc_zero (π0 π : ℕ → ℝ) : KPc π0 π 0 0 := ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

/-- the KP row is zero -/
def KPz (π : ℕ → ℝ) : Prop := π 16 = 0 ∧ π 17 = 0 ∧ π 18 = 0

/-- a carrier keeps a nonzero KP row nonzero (W > g) -/
theorem carrier_nz (d : LData) (hd : d ∈ cMaps) (x W : ℝ) (hx : 1 ≤ x) (hW : 3 * x ≤ W) (π π' : ℕ → ℝ)
    (e16 : π' 16 = -π 16) (e17 : π' 17 = -π 17)
    (e18 : π' 18 = (W - gR d x) * π 18 - (vR d x).1 * π 17 + (vR d x).2 * π 16) (h : ¬ KPz π) : ¬ KPz π' := by
  rintro ⟨z1, z2, z3⟩
  have hg : gR d x ≤ x - 1 := by
    simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gR] <;> linarith
  have a16 : π 16 = 0 := by linarith
  have a17 : π 17 = 0 := by linarith
  rw [a16, a17] at e18
  have : (W - gR d x) * π 18 = 0 := by linarith
  have a18 : π 18 = 0 := by
    rcases mul_eq_zero.1 this with h1 | h1
    · exfalso; linarith
    · exact h1
  exact h ⟨a16, a17, a18⟩

/-- a carrier does not decrease the KP lead (W ≥ 3 n, |π₁₆|, |π₁₇| ≤ π₁₈) -/
theorem carrier_grow (d : LData) (hd : d ∈ cMaps) (x W : ℝ) (hx : 1 ≤ x) (hW : 3 * x ≤ W) (π π' : ℕ → ℝ)
    (e18 : π' 18 = (W - gR d x) * π 18 - (vR d x).1 * π 17 + (vR d x).2 * π 16) (hK : KPI π) : π 18 ≤ π' 18 := by
  obtain ⟨h16, h17⟩ := hK
  have a16 := abs_le.1 h16; have a17 := abs_le.1 h17
  have h0 : 0 ≤ π 18 := le_trans (abs_nonneg _) h16
  simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [gR, vR] at e18 <;> push_cast at e18 <;>
    nlinarith [mul_le_mul_of_nonneg_left a16.1 (by linarith : (0 : ℝ) ≤ x),
      mul_le_mul_of_nonneg_left a16.2 (by linarith : (0 : ℝ) ≤ x),
      mul_le_mul_of_nonneg_left a17.1 (by linarith : (0 : ℝ) ≤ x),
      mul_le_mul_of_nonneg_left a17.2 (by linarith : (0 : ℝ) ≤ x)]

theorem uchain_stop (n : ℕ → ℝ) (t : ℕ) (y : Row) (h1 : |y.1| ≤ sc n (t + 1)) (h2 : |y.2| ≤ sc n (t + 1)) :
    UChain n (t + 1) (t + 1) 0 0 y := by
  unfold UChain; rw [Am_self, Ap_self]; simp only [zero_mul, add_zero]
  exact ⟨by linarith [neg_abs_le y.1], by linarith [le_abs_self y.1], by linarith [neg_abs_le y.2],
    by linarith [le_abs_self y.2]⟩

set_option maxHeartbeats 1000000 in
/-- **the chain invariant of the U rows** (every level-2 prefix, alive or dead) -/
theorem uchain_inv (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (F : Ent) (Y : Row)
    (hY : ∀ u, ip u Y ≤ Fs false (n 0 + 1) (n 0) u) (hY0 : KPz (pre2 n W F []) → |Y.1| ≤ n 0 ∧ |Y.2| ≤ n 0)
    (hKPI : ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) →
      (∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W) → (∀ s ≤ ws.length, 3 * n s ≤ W) →
      KPI (pre2 n W F ws)) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W) →
      (∀ s ≤ ws.length, 3 * n s ≤ W) →
      (∀ y, lev2 y = true → pre2 n W F ws y = 0) ∨
        ∃ G : ℝ, ∃ w : Row, Alive2 (pre2 n W F []) (pre2 n W F ws) G w ∧ SInv n ws.length G w ∧
          ∃ τ ≤ ws.length, ∃ e1 e2 : ℝ, (KPc (pre2 n W F []) (pre2 n W F ws) e1 e2 ∨
            (τ = 0 ∧ e1 = 1 ∧ e2 = 1 ∧ ¬ KPz (pre2 n W F []) ∧ ¬ KPz (pre2 n W F ws) ∧
              pre2 n W F [] 18 ≤ pre2 n W F ws 18)) ∧ UChain n ws.length τ e1 e2 (G • Y + w)
  | [], _, _, _ => by
    rcases lev2_inv n hn W F [] (fun _ h => by simp at h) with hz | ⟨G0, w0, hA0, hS0⟩
    · left; exact hz
    · right
      have hS1 : SInv n 0 1 (0, 0) := by
        intro u
        obtain ⟨-, hX, hZ⟩ := XZ_init n
        have : decide (Odd 0) = false := by decide
        simp [this, hX, hZ, ip]
      by_cases hz0 : KPz (pre2 n W F [])
      swap
      · refine ⟨1, (0, 0), by simp [Alive2], hS1, 0, le_rfl, 1, 1, Or.inr ⟨rfl, rfl, rfl, hz0, hz0, le_rfl⟩, ?_⟩
        have hI := ratio_body n 0 1 (0, 0) hS1 Y hY
        have hy0 : (1 : ℝ) • Y + ((0 : ℝ), (0 : ℝ)) = Y := by ext <;> simp
        rw [hy0] at hI ⊢
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := inF_coord n hn 0 Y hI
        obtain ⟨-, hX, -⟩ := XZ_init n
        have he : eps 0 = 1 := by simp [eps]
        rw [hX, he] at a1 a2 b1 b2
        unfold UChain
        simp only [List.length_nil, Am_self, Ap_self, sc_zero, prI_self, one_mul]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨hY1, hY2⟩ := hY0 hz0
      refine ⟨1, (0, 0), by simp [Alive2], hS1, 0, le_rfl, 0, 0, Or.inl (KPc_zero _ _), ?_⟩
      · have hy0 : (1 : ℝ) • Y + ((0 : ℝ), (0 : ℝ)) = Y := by ext <;> simp
        unfold UChain
        rw [hy0]
        simp only [List.length_nil, Am_self, Ap_self, sc_zero, zero_mul, add_zero]
        exact ⟨by linarith [neg_abs_le Y.1], by linarith [le_abs_self Y.1], by linarith [neg_abs_le Y.2],
          by linarith [le_abs_self Y.2]⟩
  | M :: ws, hws, hEw, h3 => by
    have hws' : ∀ M' ∈ ws, M' ∈ TierDB.midL := fun M' hM' => hws M' (List.mem_cons_of_mem _ hM')
    have hEw' : ∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W := fun s h1 h2 => hEw s h1 (by simp; omega)
    have h3' : ∀ s ≤ ws.length, 3 * n s ≤ W := fun s hs => h3 s (by simp; omega)
    have ih := uchain_inv n hn W F Y hY hY0 hKPI ws hws' hEw' h3'
    have h3x : 3 * n (ws.length + 1) ≤ W := h3 _ (by simp)
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have hm := List.all_eq_true.1 mid2_all i (List.mem_range.2 hi)
    simp only [mid2OK1] at hm
    set x := n (ws.length + 1)
    have hlen : (TierDB.midL.getD i [] :: ws).length = ws.length + 1 := rfl
    cases hq : midHint.lookup i with
    | none =>
      rw [hq] at hm
      left; intro y hy
      rw [pre2_cons n W F _ ws y hy]
      have hz : ∀ s, lev2 s = true → ev (TierDB.midL.getD i []) x W s y = 0 :=
        fun s hs => ev_zero_lev22 _ hm x W s y hs hy
      unfold nxt2; simp only [sum9']
      rw [hz 10 rfl, hz 11 rfl, hz 12 rfl, hz 13 rfl, hz 14 rfl, hz 15 rfl, hz 16 rfl, hz 17 rfl, hz 18 rfl]; ring
    | some q =>
      rw [hq] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨hs, hok⟩, hb⟩ := hm
      have hE : ∀ y, lev2 y = true → nxt2 (ev (TierDB.midL.getD i []) x W) (pre2 n W F ws) y =
          nxt2 (E2mat (dOf q.1) q.2 x W) (pre2 n W F ws) y :=
        fun y hy => nxt2_congr _ _ _ y (fun x' hx' => lookup2_sound _ _ hb x W x' y (mem_pairs2 x' y hx' hy))
      have hP : ∀ y, lev2 y = true → pre2 n W F (TierDB.midL.getD i [] :: ws) y =
          nxt2 (E2mat (dOf q.1) q.2 x W) (pre2 n W F ws) y := fun y hy => by rw [pre2_cons n W F _ ws y hy, hE y hy]
      rcases ih with hz | ⟨G, w, ⟨a1, a2, a3, a4, a5, a6⟩, hS, τ, hτ, e1, e2, hK, hU⟩
      · left; intro y hy
        rw [hP y hy]
        unfold nxt2; simp only [sum9']
        rw [hz 10 (by rfl), hz 11 (by rfl), hz 12 (by rfl), hz 13 (by rfl), hz 14 (by rfl), hz 15 (by rfl),
          hz 16 (by rfl), hz 17 (by rfl), hz 18 (by rfl)]; ring
      · right
        set d := dOf q.1
        set y := G • Y + w with hydef
        have hI : InF n ws.length y := ratio_body n _ G w hS Y hY
        refine ⟨gR d x * G, gR d x • w + vR d x, ?_, ?_, ?_⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := nxt2_U d q.2 x W (pre2 n W F ws)
          unfold Alive2
          rw [hP 10 rfl, hP 11 rfl, hP 12 rfl, hP 13 rfl, hP 14 rfl, hP 15 rfl, b1, b2, b3, b4, b5, b6,
            a1, a2, a3, a4, a5, a6]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          refine ⟨trivial, trivial, trivial, trivial, by ring, by ring⟩
        · rw [hlen]; exact SInv_step n hn ws.length G w hS d hok
        rw [smul_step, hlen]
        obtain ⟨k0, k1, k2, k3⟩ := nxt2_KP d q.2 x W (pre2 n W F ws)
        have hX3 := hint_X i hi q.1 q.2 (by rw [hq])
        have hS3 := hint_S i hi q.1 q.2 (by rw [hq])
        rcases (show q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2 ∨ q.2 = 3 by omega) with h | h | h | h
        · -- a carrier: a stop or the chains go on
          obtain ⟨e16, e17, e18⟩ := k0 h
          obtain ⟨u1, u2, u3, u4⟩ := hU
          have hPr : 0 ≤ prI n (τ + 1) (ws.length + 1) := le_trans zero_le_one (prI_ge_one n (fun u => by linarith [hn u]) _ _)
          have hstep : ∀ f1 f2 : ℝ, 0 ≤ f1 → 0 ≤ f2 → -y.1 ≤ Am n τ ws.length + f1 * prI n (τ + 1) (ws.length + 1) →
              y.1 ≤ Ap n τ ws.length + f1 * prI n (τ + 1) (ws.length + 1) →
              -y.2 ≤ Am n τ ws.length + f2 * prI n (τ + 1) (ws.length + 1) →
              y.2 ≤ Ap n τ ws.length + f2 * prI n (τ + 1) (ws.length + 1) →
              UChain n (ws.length + 1) (ws.length + 1) 0 0
                ((vR d x).1 + gR d x * y.1, (vR d x).2 + gR d x * y.2) ∨
              UChain n (ws.length + 1) τ f1 f2 ((vR d x).1 + gR d x * y.1, (vR d x).2 + gR d x * y.2) := by
            intro f1 f2 hf1 hf2 c1 c2 c3 c4
            have q1 := mul_nonneg hf1 hPr
            have q2 := mul_nonneg hf2 hPr
            rcases coord_c n hn ws.length y hI d (hX3.2 h) _ _ _ _ (by linarith [Am_ge n hn τ ws.length])
                (by linarith [Ap_ge n hn τ ws.length]) (by linarith [Am_ge n hn τ ws.length])
                (by linarith [Ap_ge n hn τ ws.length]) c1 c2 c3 c4 with ⟨r1, r2⟩ | ⟨r1, r2, r3, r4⟩
            · exact Or.inl (uchain_stop n _ _ r1 r2)
            · right; unfold UChain
              rw [Am_succ n τ ws.length hτ, Ap_succ n τ ws.length hτ, prI_succ n _ _ (by omega)]
              exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          rcases hK with hK | ⟨rfl, rfl, rfl, hz0, hnz, h18⟩
          · have he1 : 0 ≤ e1 := by rcases hK.1 with r | ⟨r, -⟩ <;> linarith
            have he2 : 0 ≤ e2 := by rcases hK.2.1 with r | ⟨r, -⟩ <;> linarith
            rcases hstep e1 e2 he1 he2 u1 u2 u3 u4 with hU' | hU'
            · exact ⟨ws.length + 1, le_rfl, 0, 0, Or.inl (KPc_zero _ _), hU'⟩
            · refine ⟨τ, by omega, e1, e2, Or.inl ?_, hU'⟩
              rw [KPc, hP 16 rfl, hP 17 rfl, e16, e17, abs_neg, abs_neg]; exact hK
          · -- the KP row is alive since the start (carriers only)
            rcases hstep 1 1 zero_le_one zero_le_one u1 u2 u3 u4 with hU' | hU'
            · exact ⟨ws.length + 1, le_rfl, 0, 0, Or.inl (KPc_zero _ _), hU'⟩
            · refine ⟨0, Nat.zero_le _, 1, 1, Or.inr ⟨rfl, rfl, rfl, hz0, ?_, ?_⟩, hU'⟩
              · intro hz; apply carrier_nz d (hX3.2 h) x W (hn _) h3x (pre2 n W F ws) _ ?_ ?_ ?_ hnz hz
                · rw [hP 16 rfl, e16]
                · rw [hP 17 rfl, e17]
                · rw [hP 18 rfl, e18]
              · have := carrier_grow d (hX3.2 h) x W (hn _) h3x (pre2 n W F ws) (pre2 n W F (TierDB.midL.getD i [] :: ws)) (by rw [hP 18 rfl, e18])
                  (hKPI ws hws' hEw' h3')
                linarith
        · -- a C1 letter: a stop moved by (1, 0)
          obtain ⟨e16, e17, -⟩ := k1 h
          obtain ⟨ev, eg⟩ := subA_v d x
          obtain ⟨r1, r2⟩ := coord_x n hn ws.length y hI _ (hS3.1 h)
          refine ⟨ws.length + 1, le_rfl, 1, 0, Or.inl ⟨Or.inr ⟨rfl, ?_, ?_⟩, Or.inl rfl, Or.inr rfl⟩, ?_⟩
          · rw [hP 16 rfl, e16, a3]
          · rw [hP 17 rfl, e17, a4]
          · unfold UChain; rw [Am_self, Ap_self, prI_self, ev, eg]
            simp only [one_mul, zero_mul, add_zero]
            have := abs_le.1 r1; have := abs_le.1 r2
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · -- an FC letter: a stop moved by (0, 1)
          obtain ⟨e16, e17, -⟩ := k2 h
          obtain ⟨ev, eg⟩ := subB_v d x
          obtain ⟨r1, r2⟩ := coord_x n hn ws.length y hI _ (hS3.2 h)
          refine ⟨ws.length + 1, le_rfl, 0, 1, Or.inl ⟨Or.inl rfl, Or.inr ⟨rfl, ?_, ?_⟩, Or.inl rfl⟩, ?_⟩
          · rw [hP 16 rfl, e16, a1, abs_neg]
          · rw [hP 17 rfl, e17, a2, abs_neg]
          · unfold UChain; rw [Am_self, Ap_self, prI_self, ev, eg]
            simp only [one_mul, zero_mul, add_zero]
            have := abs_le.1 r1; have := abs_le.1 r2
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · -- an X or uT letter: a stop
          obtain ⟨r1, r2⟩ := coord_x n hn ws.length y hI d (hX3.1 h)
          exact ⟨ws.length + 1, le_rfl, 0, 0, Or.inl (KPc_zero _ _), uchain_stop n _ _ r1 r2⟩

end EL.S139
