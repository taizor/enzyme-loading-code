/-
  Phase 07 (A): the position hull lemma (POSITION_HULL_LEMMA.md), general part.
  * A1 `hex_eq_diff`, `seg_eq_diff`: the hexagon H = {|x|, |y|, |x + y| ≤ 1} is Δ₁ - Δ₁ (Δ₁ = conv{0, e₁, e₂}),
    [-1, 1] = [0, 1] - [0, 1]; the decomposition is constructive (positive and negative parts).
  * A2 `form_translate`, `kappa_translate`, `complex_translate`: with v_i = p_i - q_i and c = Σ q_i, the positions
    y(T_k) = Σ_{i<k} v_i satisfy y(T_k) + c = Σ_{i<k} p_i + Σ_{k≤i<n} q_i ∈ nΔ₁, κ + c = Σ p_i ∈ nΔ₁, and points on
    the segments between consecutive forms (complexes) also lie in nΔ₁ after the translation.
  * A3 `realizable_in_hull`: the realizable positions (A) move by one common translation into the correlated set (B),
    which lies in the independent hull (C) = product of copies of nΔ₁.  Only the inclusion is proved (not A = B = C).
  * A6 `multiaffine_vertex`: a function that is affine in each of finitely many position blocks, each block a convex
    combination of finitely many vertices, takes a convex combination of its values at vertex tuples (coefficients ≥ 0,
    sum 1, product weights); any module of values (e.g. 20 × 20 matrices); `convex_in_cone` connects it to the cones.
-/
import Mathlib
import EnzymeLoadingLean.SupportFn

namespace EL.Hull
open EL.Support

/-! ### A1: the root polytope -/

/-- the triangle s·Δ₁ = {a, b ≥ 0, a + b ≤ s} -/
def tri (s : ℝ) (p : Row) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ s

/-- the hexagon of the step region -/
def hex (v : Row) : Prop := |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ |v.1 + v.2| ≤ 1

/-- positive and negative parts -/
noncomputable def ppart (v : Row) : Row := (max v.1 0, max v.2 0)
noncomputable def npart (v : Row) : Row := (max (-v.1) 0, max (-v.2) 0)

theorem ppart_sub_npart (v : Row) : ppart v - npart v = v := by
  obtain ⟨x, y⟩ := v
  simp only [ppart, npart, Prod.mk_sub_mk]
  congr 1 <;> simp only [max_def] <;> split_ifs <;> linarith

theorem ppart_tri (v : Row) (h : hex v) : tri 1 (ppart v) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨hx, hy, hxy⟩ := h
  simp only [abs_le] at hx hy hxy
  refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
  simp only [ppart, max_def]; split_ifs <;> linarith

theorem npart_tri (v : Row) (h : hex v) : tri 1 (npart v) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨hx, hy, hxy⟩ := h
  simp only [abs_le] at hx hy hxy
  refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
  simp only [npart, max_def]; split_ifs <;> linarith

/-- **H = Δ₁ - Δ₁** (both inclusions; the decomposition v = v⁺ - v⁻ is explicit) -/
theorem hex_eq_diff (v : Row) : hex v ↔ ∃ p q : Row, tri 1 p ∧ tri 1 q ∧ v = p - q := by
  constructor
  · intro h; exact ⟨ppart v, npart v, ppart_tri v h, npart_tri v h, (ppart_sub_npart v).symm⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩, rfl⟩
    simp only [hex, Prod.mk_sub_mk, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **[-1, 1] = [0, 1] - [0, 1]** (first tier, one kinase route) -/
theorem seg_eq_diff (x : ℝ) : |x| ≤ 1 ↔ ∃ p q : ℝ, (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) ∧ x = p - q := by
  constructor
  · intro h; rw [abs_le] at h
    refine ⟨max x 0, max (-x) 0, ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩,
      ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩, ?_⟩
    simp only [max_def]; split_ifs <;> linarith
  · rintro ⟨p, q, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩; rw [abs_le]; constructor <;> linarith

/-! ### sums of points of triangles -/

theorem tri_add (s t : ℝ) (p q : Row) (hp : tri s p) (hq : tri t q) : tri (s + t) (p + q) := by
  obtain ⟨h1, h2, h3⟩ := hp; obtain ⟨h4, h5, h6⟩ := hq
  simp only [tri, Prod.fst_add, Prod.snd_add]; refine ⟨by linarith, by linarith, by linarith⟩

theorem tri_zero : tri 0 0 := by simp [tri]

theorem tri_mono (s t : ℝ) (h : s ≤ t) (p : Row) (hp : tri s p) : tri t p := ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩

theorem tri_sum (f : ℕ → Row) (hf : ∀ i, tri 1 (f i)) (a b : ℕ) :
    tri ((b - a : ℕ) : ℝ) (∑ i ∈ Finset.Ico a b, f i) := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rcases le_or_gt a b with h | h
    · rw [Finset.sum_Ico_succ_top h]
      have := tri_add _ 1 _ _ ih (hf b)
      convert this using 2; rw [show b + 1 - a = (b - a) + 1 by omega]; push_cast; ring
    · rw [Finset.Ico_eq_empty (by omega)]; exact tri_mono 0 _ (by positivity) _ tri_zero

/-- convexity of s·Δ₁ -/
theorem tri_convex (s θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (p q : Row) (hp : tri s p) (hq : tri s q) :
    tri s ((1 - θ) • p + θ • q) := by
  obtain ⟨a1, a2, a3⟩ := hp; obtain ⟨b1, b2, b3⟩ := hq
  simp only [tri, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### A2: positions along a tier and the common translation -/

/-- y(T_k) = Σ_{i<k} v_i -/
def pos (v : ℕ → Row) (k : ℕ) : Row := ∑ i ∈ Finset.range k, v i

/-- **forms**: y(T_k) + c = Σ_{i<k} p_i + Σ_{k≤i<n} q_i with c = Σ_{i<n} q_i -/
theorem form_translate (p q : ℕ → Row) (n k : ℕ) (hk : k ≤ n) :
    pos (fun i => p i - q i) k + ∑ i ∈ Finset.range n, q i =
      ∑ i ∈ Finset.range k, p i + ∑ i ∈ Finset.Ico k n, q i := by
  unfold pos
  rw [Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico q hk]; abel

/-- ... hence every form lies in nΔ₁ after the translation -/
theorem form_in_tri (p q : ℕ → Row) (hp : ∀ i, tri 1 (p i)) (hq : ∀ i, tri 1 (q i)) (n k : ℕ) (hk : k ≤ n) :
    tri n (pos (fun i => p i - q i) k + ∑ i ∈ Finset.range n, q i) := by
  rw [form_translate p q n k hk]
  have h1 := tri_sum p hp 0 k; have h2 := tri_sum q hq k n
  rw [Finset.range_eq_Ico]
  have := tri_add _ _ _ _ h1 h2
  convert this using 1; rw [Nat.sub_zero, Nat.cast_sub hk]; ring

/-- **top form**: κ + c = Σ p_i ∈ nΔ₁ -/
theorem kappa_translate (p q : ℕ → Row) (hp : ∀ i, tri 1 (p i)) (n : ℕ) :
    pos (fun i => p i - q i) n + ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i ∧
      tri n (∑ i ∈ Finset.range n, p i) := by
  refine ⟨by rw [form_translate p q n n le_rfl]; simp, ?_⟩
  have := tri_sum p hp 0 n; rw [Finset.range_eq_Ico]; simpa using this

/-- **complexes**: a point y(T_k) + θ v_k (θ ∈ [0, 1], the kinase complexes θ = 1 - α, the phosphatase complexes
θ = α) lies in nΔ₁ after the translation -/
theorem complex_translate (p q : ℕ → Row) (hp : ∀ i, tri 1 (p i)) (hq : ∀ i, tri 1 (q i)) (n k : ℕ) (hk : k < n)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    tri n (pos (fun i => p i - q i) k + θ • (p k - q k) + ∑ i ∈ Finset.range n, q i) := by
  have e : pos (fun i => p i - q i) k + θ • (p k - q k) + ∑ i ∈ Finset.range n, q i =
      (1 - θ) • (pos (fun i => p i - q i) k + ∑ i ∈ Finset.range n, q i) +
        θ • (pos (fun i => p i - q i) (k + 1) + ∑ i ∈ Finset.range n, q i) := by
    simp only [pos, Finset.sum_range_succ]; module
  rw [e]
  exact tri_convex _ θ h0 h1 _ _ (form_in_tri p q hp hq n k hk.le) (form_in_tri p q hp hq n (k + 1) hk)

/-! ### A3: realizable positions, the correlated set and the independent hull -/

/-- the positions of a tier with steps v (forms T_0..T_n, complexes at θ_k, top form): (A) when v_i ∈ H -/
structure TierPos (n : ℕ) where
  form : Fin (n + 1) → Row
  cpx : Fin n → Row
  kappa : Row

/-- the positions produced by steps v and complex parameters θ -/
def positions (n : ℕ) (v : ℕ → Row) (θ : ℕ → ℝ) : TierPos n :=
  ⟨fun k => pos v k, fun k => pos v k + θ k • v k, pos v n⟩

/-- (A) realizable: every step in the hexagon, every complex parameter in [0, 1] -/
def Realizable (n : ℕ) (P : TierPos n) : Prop :=
  ∃ (v : ℕ → Row) (θ : ℕ → ℝ), (∀ i, hex (v i)) ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧ P = positions n v θ

/-- translate every position by c -/
def translate (n : ℕ) (P : TierPos n) (c : Row) : TierPos n := ⟨fun k => P.form k + c, fun k => P.cpx k + c, P.kappa + c⟩

/-- (B) correlated: positions of steps p_i - q_i with p_i, q_i ∈ Δ₁, translated by Σ q_i -/
def Correlated (n : ℕ) (P : TierPos n) : Prop :=
  ∃ (p q : ℕ → Row) (θ : ℕ → ℝ), (∀ i, tri 1 (p i)) ∧ (∀ i, tri 1 (q i)) ∧ (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
    P = translate n (positions n (fun i => p i - q i) θ) (∑ i ∈ Finset.range n, q i)

/-- (C) the independent hull: every position block independently in nΔ₁ -/
def IndepHull (n : ℕ) (P : TierPos n) : Prop := (∀ k, tri n (P.form k)) ∧ (∀ k, tri n (P.cpx k)) ∧ tri n P.kappa

/-- **B ⊆ C** -/
theorem correlated_in_hull (n : ℕ) (P : TierPos n) (h : Correlated n P) : IndepHull n P := by
  obtain ⟨p, q, θ, hp, hq, hθ, rfl⟩ := h
  refine ⟨fun k => form_in_tri p q hp hq n k (Nat.lt_succ_iff.1 k.2), fun k => ?_, ?_⟩
  · exact complex_translate p q hp hq n k k.2 (θ k) (hθ k).1 (hθ k).2
  · exact form_in_tri p q hp hq n n le_rfl

/-- **A → B**: a realizable position set moves by one common translation c into the correlated set -/
theorem realizable_to_correlated (n : ℕ) (P : TierPos n) (h : Realizable n P) :
    ∃ c, Correlated n (translate n P c) := by
  obtain ⟨v, θ, hv, hθ, rfl⟩ := h
  refine ⟨∑ i ∈ Finset.range n, npart (v i), ppart ∘ v, npart ∘ v, θ, fun i => ppart_tri _ (hv i),
    fun i => npart_tri _ (hv i), hθ, ?_⟩
  have : (fun i => (ppart ∘ v) i - (npart ∘ v) i) = v := by funext i; exact ppart_sub_npart (v i)
  rw [this]; rfl

/-- **A ⊆ C up to translation** -/
theorem realizable_in_hull (n : ℕ) (P : TierPos n) (h : Realizable n P) : ∃ c, IndepHull n (translate n P c) := by
  obtain ⟨c, hc⟩ := realizable_to_correlated n P h
  exact ⟨c, correlated_in_hull n _ hc⟩

/-! ### A6: multi-affine vertex reduction -/

section multiaffine
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- x is a convex combination of the points of a finite list -/
def IsConvexComb {E : Type*} [AddCommGroup E] [Module ℝ E] (V : List E) (x : E) : Prop :=
  ∃ w : List (ℝ × E), (∀ q ∈ w, 0 ≤ q.1 ∧ q.2 ∈ V) ∧ (w.map Prod.fst).sum = 1 ∧ x = (w.map (fun q => q.1 • q.2)).sum

/-- f is affine in block j: convex combinations in that block (others fixed) pass through f -/
def BlockAffine (f : (ℕ → Row) → M) : Prop :=
  ∀ (j : ℕ) (x : ℕ → Row) (w : List (ℝ × Row)), (w.map Prod.fst).sum = 1 →
    f (Function.update x j (w.map (fun q => q.1 • q.2)).sum) = (w.map (fun q => q.1 • f (Function.update x j q.2))).sum

theorem sum_map_flatten {α β γ : Type*} [AddCommMonoid γ] (l : List α) (g : α → List β) (h : β → γ) :
    (((l.map g).flatten).map h).sum = (l.map (fun a => ((g a).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons, ih]

/-- the vertex tuples: blocks j < k at vertices of V j, blocks ≥ k as in x -/
def VertexTuples (V : ℕ → List Row) (x : ℕ → Row) (k : ℕ) : Set (ℕ → Row) :=
  {x' | (∀ j < k, x' j ∈ V j) ∧ ∀ j ≥ k, x' j = x j}

theorem smul_sum_list (c : ℝ) (l : List (ℝ × M)) :
    c • (l.map (fun q => q.1 • q.2)).sum = (l.map (fun q => (c * q.1) • q.2)).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp [smul_add, ih, smul_smul]

/-- **multi-affine vertex reduction**: if f is affine in every block and every block j < k of x is a convex
combination of V j, then f x is a convex combination of the values of f at vertex tuples (blocks < k at vertices,
the others unchanged); with k = all blocks, of values at full vertex tuples -/
theorem multiaffine_vertex (f : (ℕ → Row) → M) (hf : BlockAffine f) (V : ℕ → List Row) (x : ℕ → Row) :
    ∀ k, (∀ j < k, IsConvexComb (V j) (x j)) →
      ∃ w : List (ℝ × M), (∀ q ∈ w, 0 ≤ q.1 ∧ ∃ x' ∈ VertexTuples V x k, q.2 = f x') ∧ (w.map Prod.fst).sum = 1 ∧
        f x = (w.map (fun q => q.1 • q.2)).sum
  | 0, _ => ⟨[(1, f x)], by
      intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact ⟨zero_le_one, x, ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => rfl⟩, rfl⟩, by simp, by simp⟩
  | k + 1, hx => by
    obtain ⟨w, hw, hs, hfx⟩ := multiaffine_vertex f hf V x k (fun j hj => hx j (by omega))
    obtain ⟨u, hu, hus, hxk⟩ := hx k (by omega)
    -- expand every term f x' at block k
    have expand : ∀ q ∈ w, ∃ l : List (ℝ × M), (∀ r ∈ l, 0 ≤ r.1 ∧ ∃ x'' ∈ VertexTuples V x (k + 1), r.2 = f x'') ∧
        (l.map Prod.fst).sum = 1 ∧ q.2 = (l.map (fun r => r.1 • r.2)).sum := by
      intro q hq
      obtain ⟨h0, x', ⟨hlt, hge⟩, hq2⟩ := hw q hq
      refine ⟨u.map (fun r => (r.1, f (Function.update x' k r.2))), ?_, ?_, ?_⟩
      · intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
        refine ⟨(hu r' hr').1, Function.update x' k r'.2, ⟨fun j hj => ?_, fun j hj => ?_⟩, rfl⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · rw [Function.update_of_ne (by omega)]; exact hlt j h
          · subst h; rw [Function.update_self]; exact (hu r' hr').2
        · rw [Function.update_of_ne (by omega)]; exact hge j (by omega)
      · simpa [List.map_map, Function.comp_def] using hus
      · have : x' = Function.update x' k (x k) := by
          funext j; by_cases h : j = k
          · subst h; rw [Function.update_self]; exact hge j le_rfl
          · rw [Function.update_of_ne h]
        rw [hq2, this, hxk, hf k x' u hus]
        simp [List.map_map, Function.comp_def, Function.update_idem]
    choose l hl1 hl2 hl3 using expand
    refine ⟨(w.attach.map (fun q => (l q.1 q.2).map (fun r => (q.1.1 * r.1, r.2)))).flatten, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨L, hL, hr⟩ := List.mem_flatten.1 hr
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hL
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      exact ⟨mul_nonneg (hw q.1 q.2).1 (hl1 q.1 q.2 r' hr').1, (hl1 q.1 q.2 r' hr').2⟩
    · rw [sum_map_flatten]
      have : ∀ q ∈ w.attach, ((((l q.1 q.2).map (fun r => (q.1.1 * r.1, r.2))).map Prod.fst).sum) = q.1.1 := by
        intro q _
        rw [List.map_map]
        change ((l q.1 q.2).map (fun r => q.1.1 * r.1)).sum = q.1.1
        rw [List.sum_map_mul_left, hl2 q.1 q.2, mul_one]
      rw [List.map_congr_left this, List.attach_map_val (f := Prod.fst)]; exact hs
    · rw [hfx, sum_map_flatten, ← List.attach_map_val (l := w) (f := fun q : ℝ × M => q.1 • q.2)]
      congr 1
      apply List.map_congr_left
      intro q _
      rw [hl3 q.1 q.2, smul_sum_list, List.map_map]
      rfl

end multiaffine

end EL.Hull
