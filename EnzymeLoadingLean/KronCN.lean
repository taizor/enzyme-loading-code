/-
  Phase 24: nonnegative coefficients by one evaluation at a Kronecker point.

  A polynomial p in four variables with exponents < S and with Σ|c| < 2^(w−1) is determined by its value at
  X_v = 2^(w·S^v): the value is Σ_i c_i 2^(w i) over the S^4 monomial indices i, and after adding
  OFF = Σ_i 2^(w−1) 2^(w i) every block of w bits holds c_i + 2^(w−1) ∈ [0, 2^w).  So all coefficients are ≥ 0 iff the
  top bit of every block is set, i.e. (value + OFF) &&& OFF = OFF — one big-integer evaluation and one `land`
  (`kron_cn`).  The kernel computes the value with GMP integers, without expanding any polynomial.
-/
import EnzymeLoadingLean.PolyCert
import Mathlib

namespace EL.Kron
open EL

/-! ## blocks of bits -/

/-- Σ_{i<K} d_i 2^(w i) -/
def dsum (w : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => dsum w d K + d K * 2 ^ (w * K)

theorem dsum_lt (w : Nat) (d : Nat → Nat) (hd : ∀ i, d i < 2 ^ w) : ∀ K, dsum w d K < 2 ^ (w * K)
  | 0 => by simp [dsum]
  | K + 1 => by
    have ih := dsum_lt w d hd K
    have h2 : d K + 1 ≤ 2 ^ w := hd K
    calc dsum w d K + d K * 2 ^ (w * K) < 2 ^ (w * K) + d K * 2 ^ (w * K) := by omega
      _ = (d K + 1) * 2 ^ (w * K) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * K) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (w * (K + 1)) := by rw [← pow_add]; ring_nf

theorem dsum_testBit (w : Nat) (d : Nat → Nat) (hd : ∀ i, d i < 2 ^ w) :
    ∀ K i b, i < K → b < w → (dsum w d K).testBit (w * i + b) = (d i).testBit b
  | 0, i, b, hi, _ => absurd hi (by omega)
  | K + 1, i, b, hi, hb => by
    show (dsum w d K + d K * 2 ^ (w * K)).testBit (w * i + b) = (d i).testBit b
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have hlt : w * i + b < w * K := by
        have : w * (i + 1) ≤ w * K := Nat.mul_le_mul_left _ h
        rw [Nat.mul_succ] at this; omega
      have e1 := Nat.testBit_mod_two_pow (dsum w d K + d K * 2 ^ (w * K)) (w * K) (w * i + b)
      have e2 := Nat.testBit_mod_two_pow (dsum w d K) (w * K) (w * i + b)
      rw [Nat.add_mul_mod_self_right] at e1
      simp only [hlt, decide_true, Bool.true_and] at e1 e2
      rw [← e1, e2]
      exact dsum_testBit w d hd K i b h hb
    · have hlt := dsum_lt w d hd i
      have hdiv : (dsum w d i + d i * 2 ^ (w * i)) / 2 ^ (w * i) = d i := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      rw [show w * i + b = b + w * i by ring, ← Nat.testBit_div_two_pow, hdiv]

/-- if (Σ d_i 2^(wi)) &&& (Σ 2^(w−1) 2^(wi)) = Σ 2^(w−1) 2^(wi), every block has its top bit -/
theorem top_bits (w : Nat) (hw : 1 ≤ w) (d : Nat → Nat) (hd : ∀ i, d i < 2 ^ w) (K : Nat)
    (h : dsum w d K &&& dsum w (fun _ => 2 ^ (w - 1)) K = dsum w (fun _ => 2 ^ (w - 1)) K) :
    ∀ i < K, 2 ^ (w - 1) ≤ d i := by
  intro i hi
  have hc : ∀ j : ℕ, (fun _ : ℕ => 2 ^ (w - 1)) j < 2 ^ w := fun _ => Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 := congrArg (fun z => z.testBit (w * i + (w - 1))) h
  simp only [Nat.testBit_land] at h1
  rw [dsum_testBit w _ hc K i (w - 1) hi (by omega), dsum_testBit w d hd K i (w - 1) hi (by omega),
    Nat.testBit_two_pow_self, Bool.and_true] at h1
  exact Nat.ge_two_pow_of_testBit h1

/-- the closed form of OFF used by the checks -/
theorem dsum_const (w : Nat) (hw : 1 ≤ w) (K : Nat) :
    dsum w (fun _ => 2 ^ (w - 1)) K = 2 ^ (w - 1) * ((2 ^ (w * K) - 1) / (2 ^ w - 1)) := by
  have hg : ∀ K, (2 ^ w - 1) * dsum w (fun _ => 1) K = 2 ^ (w * K) - 1 := by
    intro K; induction K with
    | zero => simp [dsum]
    | succ K ih =>
      simp only [dsum, one_mul, Nat.mul_add, ih]
      have h1 : 1 ≤ 2 ^ (w * K) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      rw [mul_one, pow_add]
      have h3 : 1 ≤ 2 ^ (w * K) * 2 ^ w := Nat.one_le_iff_ne_zero.2 (by positivity)
      zify [h1, h2, h3]; ring
  have hs : ∀ K, dsum w (fun _ => 2 ^ (w - 1)) K = 2 ^ (w - 1) * dsum w (fun _ => 1) K := by
    intro K; induction K with
    | zero => simp [dsum]
    | succ K ih => simp only [dsum, ih]; ring
  have hpos : 0 < 2 ^ w - 1 := by have : 2 ≤ 2 ^ w := by
                                    calc 2 = 2 ^ 1 := by norm_num
                                      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
                                  omega
  rw [hs, ← hg K, Nat.mul_div_cancel_left _ hpos]

/-! ## integer evaluation -/

def monoZ : (Nat → Int) → Mono → Int
  | _, [] => 1
  | x, a :: e => x 0 ^ a * monoZ (fun i => x (i + 1)) e

def evalZ (x : Nat → Int) : Poly → Int
  | [] => 0
  | t :: p => t.1 * monoZ x t.2 + evalZ x p

theorem monoZ_cast (x : Nat → Int) (e : Mono) : ((monoZ x e : Int) : ℝ) = monoEval (fun i => (x i : ℝ)) e := by
  induction e generalizing x with
  | nil => simp [monoZ, monoEval]
  | cons a e ih => simp [monoZ, monoEval, ih]

theorem evalZ_cast (x : Nat → Int) (p : Poly) : ((evalZ x p : Int) : ℝ) = Poly.eval (fun i => (x i : ℝ)) p := by
  induction p with
  | nil => simp [evalZ, Poly.eval]
  | cons t p ih => obtain ⟨c, e⟩ := t; simp [evalZ, Poly.eval, ih, monoZ_cast]

/-! ## monomial indices -/

def idx (S : Nat) (e : Mono) : Nat := e.getD 0 0 + S * (e.getD 1 0 + S * (e.getD 2 0 + S * e.getD 3 0))

/-- the monomials of p have at most four variables, each exponent < S -/
def BoxOK (S : Nat) (p : Poly) : Prop := ∀ t ∈ p, t.2.length ≤ 4 ∧ ∀ v < 4, t.2.getD v 0 < S

def normA (p : Poly) : Nat := (p.map (fun t => t.1.natAbs)).sum

theorem monoEval4 (x : Nat → ℝ) (e : Mono) (h : e.length ≤ 4) :
    monoEval x e = x 0 ^ e.getD 0 0 * x 1 ^ e.getD 1 0 * x 2 ^ e.getD 2 0 * x 3 ^ e.getD 3 0 := by
  rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, e⟩⟩⟩⟩⟩ <;> simp_all [monoEval] <;> first | omega | ring

theorem idx_lt (S : Nat) (e : Mono) (h : ∀ v < 4, e.getD v 0 < S) : idx S e < S ^ 4 := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  unfold idx
  have : e.getD 2 0 + S * e.getD 3 0 + 1 ≤ S * S := by nlinarith
  have : e.getD 1 0 + S * (e.getD 2 0 + S * e.getD 3 0) + 1 ≤ S * S * S := by nlinarith
  nlinarith

/-- the value of a monomial with index i at a real point -/
noncomputable def mval (S : Nat) (x : Nat → ℝ) (i : Nat) : ℝ :=
  x 0 ^ (i % S) * x 1 ^ (i / S % S) * x 2 ^ (i / S / S % S) * x 3 ^ (i / S / S / S)

theorem mval_nonneg (S : Nat) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Nat) : 0 ≤ mval S x i := by
  unfold mval; have := hx 0; have := hx 1; have := hx 2; have := hx 3; positivity

theorem monoEval_idx (S : Nat) (hS : 0 < S) (x : Nat → ℝ) (e : Mono) (hl : e.length ≤ 4)
    (h : ∀ v < 4, e.getD v 0 < S) : monoEval x e = mval S x (idx S e) := by
  rw [monoEval4 x e hl]
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  unfold mval idx
  have d1 : (e.getD 0 0 + S * (e.getD 1 0 + S * (e.getD 2 0 + S * e.getD 3 0))) / S
      = e.getD 1 0 + S * (e.getD 2 0 + S * e.getD 3 0) := by
    rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt h0, zero_add]
  have d2 : (e.getD 1 0 + S * (e.getD 2 0 + S * e.getD 3 0)) / S = e.getD 2 0 + S * e.getD 3 0 := by
    rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt h1, zero_add]
  have d3 : (e.getD 2 0 + S * e.getD 3 0) / S = e.getD 3 0 := by
    rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt h2, zero_add]
  rw [d1, d2, d3, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

/-! ## coefficients by index -/

def coefI (S : Nat) (p : Poly) (i : Nat) : Int := ((p.filter (fun t => idx S t.2 == i)).map (·.1)).sum

theorem coefI_cons (S : Nat) (t : Int × Mono) (p : Poly) (i : Nat) :
    coefI S (t :: p) i = (if idx S t.2 = i then t.1 else 0) + coefI S p i := by
  unfold coefI; by_cases h : idx S t.2 = i <;> simp [h]

theorem coefI_abs (S : Nat) (p : Poly) (i : Nat) : |(coefI S p i : ℝ)| ≤ normA p := by
  induction p with
  | nil => simp [coefI, normA]
  | cons t p ih =>
    rw [coefI_cons]
    have : normA (t :: p) = t.1.natAbs + normA p := by simp [normA]
    rw [this]; push_cast
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    split_ifs
    · rw [Nat.cast_natAbs, Int.cast_abs]
    · simp

theorem group (S : Nat) (f : Nat → ℝ) (p : Poly) (hidx : ∀ t ∈ p, idx S t.2 < S ^ 4) :
    (p.map (fun t => (t.1 : ℝ) * f (idx S t.2))).sum =
      ∑ i ∈ Finset.range (S ^ 4), (coefI S p i : ℝ) * f i := by
  induction p with
  | nil => simp [coefI]
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, ih (fun t' ht' => hidx t' (List.mem_cons_of_mem _ ht'))]
    simp only [coefI_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (idx S t.2) (fun j _ hj => by simp [Ne.symm hj])
      (fun h => absurd (Finset.mem_range.2 (hidx t List.mem_cons_self)) h)]
    simp

theorem eval_group (S : Nat) (f : Nat → ℝ) (x : Nat → ℝ) (p : Poly) (hidx : ∀ t ∈ p, idx S t.2 < S ^ 4)
    (hm : ∀ t ∈ p, monoEval x t.2 = f (idx S t.2)) :
    Poly.eval x p = ∑ i ∈ Finset.range (S ^ 4), (coefI S p i : ℝ) * f i := by
  rw [← group S f p hidx]
  induction p with
  | nil => simp [Poly.eval]
  | cons t p ih =>
    obtain ⟨c, e⟩ := t
    simp only [Poly.eval, List.map_cons, List.sum_cons]
    rw [hm _ List.mem_cons_self, ih (fun t' ht' => hidx t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hm t' (List.mem_cons_of_mem _ ht'))]

/-! ## the Kronecker point and the check -/

def Xk (S w : Nat) (v : Nat) : Int := 2 ^ (w * S ^ v)

def offN (S w : Nat) : Nat := 2 ^ (w - 1) * ((2 ^ (w * S ^ 4) - 1) / (2 ^ w - 1))

/-- the check on the value N at the Kronecker point -/
def kronOK (S w : Nat) (N : Int) : Bool :=
  decide (0 ≤ N + offN S w) && (((N + offN S w).toNat &&& offN S w) == offN S w)

theorem monoEval_Xk (S w : Nat) (e : Mono) (hl : e.length ≤ 4) :
    monoEval (fun v => ((Xk S w v : Int) : ℝ)) e = 2 ^ (w * idx S e) := by
  rw [monoEval4 _ e hl]
  simp only [Xk, Int.cast_pow, Int.cast_ofNat, ← pow_mul, ← pow_add, idx]
  congr 1; ring

/-- **nonnegative coefficients from one evaluation** -/
theorem kron_cn (S w : Nat) (hS : 0 < S) (hw : 1 ≤ w) (p : Poly) (hbox : BoxOK S p)
    (hH : normA p < 2 ^ (w - 1)) (hchk : kronOK S w (evalZ (Xk S w) p) = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ Poly.eval x p := by
  have hidx : ∀ t ∈ p, idx S t.2 < S ^ 4 := fun t ht => idx_lt S t.2 (hbox t ht).2
  set K := S ^ 4
  set c := coefI S p
  have hc : ∀ i, |(c i : ℝ)| < 2 ^ (w - 1) := fun i =>
    lt_of_le_of_lt (coefI_abs S p i) (by exact_mod_cast hH)
  have hcZ : ∀ i, |c i| < 2 ^ (w - 1) := fun i => by
    have := hc i; rw [← Int.cast_abs] at this; exact_mod_cast this
  -- digits
  set d : Nat → Nat := fun i => (c i + 2 ^ (w - 1)).toNat
  have hdZ : ∀ i, (d i : Int) = c i + 2 ^ (w - 1) := fun i => by
    have := abs_lt.1 (hcZ i); simp only [d]; rw [Int.toNat_of_nonneg (by linarith)]
  have hw2 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd : ∀ i, d i < 2 ^ w := fun i => by
    have h1 := hdZ i; have h2 := (abs_lt.1 (hcZ i)).2
    have : (d i : Int) < 2 ^ w := by rw [h1, hw2]; linarith
    exact_mod_cast this
  -- the value at the Kronecker point
  have hval : (evalZ (Xk S w) p : ℝ) = ∑ i ∈ Finset.range K, (c i : ℝ) * 2 ^ (w * i) := by
    rw [evalZ_cast]
    exact eval_group S (fun i => 2 ^ (w * i)) _ p hidx (fun t ht => monoEval_Xk S w t.2 (hbox t ht).1)
  have hdsum : ∀ (f : Nat → Nat) (n : Nat), (dsum w f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) * 2 ^ (w * i) := by
    intro f n; induction n with
    | zero => simp [dsum]
    | succ n ih => rw [dsum, Finset.sum_range_succ, ← ih]; push_cast; ring
  have hoff : (offN S w : ℝ) = ∑ i ∈ Finset.range K, (2 : ℝ) ^ (w - 1) * 2 ^ (w * i) := by
    rw [offN, ← dsum_const w hw, hdsum]; push_cast; rfl
  have hsum : ((evalZ (Xk S w) p + offN S w : Int) : ℝ) = (dsum w d K : ℝ) := by
    push_cast; rw [hval, hoff, hdsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := hdZ i
    have : ((d i : Int) : ℝ) = (c i : ℝ) + 2 ^ (w - 1) := by rw [this]; push_cast; ring
    rw [show ((d i : ℕ) : ℝ) = ((d i : Int) : ℝ) by push_cast; rfl, this]; ring
  have hsumZ : evalZ (Xk S w) p + offN S w = (dsum w d K : Int) := by exact_mod_cast hsum
  -- the check gives the top bits
  simp only [kronOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rw [hsumZ, Int.toNat_natCast, offN, ← dsum_const w hw] at hchk
  have htop := top_bits w hw d hd K hchk.2
  have hcnn : ∀ i < K, 0 ≤ c i := fun i hi => by
    have h1 := hdZ i; have h2 : (2 ^ (w - 1) : Int) ≤ d i := by exact_mod_cast htop i hi
    linarith
  -- the value at x
  rw [eval_group S (mval S x) x p hidx (fun t ht => monoEval_idx S hS x t.2 (hbox t ht).1 (hbox t ht).2)]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (by exact_mod_cast hcnn i (Finset.mem_range.1 hi))
    (mval_nonneg S x hx i))

/-- the positivity test: nonnegative coefficients and constant coefficient ≥ 1 -/
def kronPos (S w : Nat) (N : Int) : Bool :=
  kronOK S w N && decide (2 ^ (w - 1) < (N + offN S w).toNat % 2 ^ w)

theorem dsum_mod (w : Nat) (d : Nat → Nat) (hd : ∀ i, d i < 2 ^ w) : ∀ K, 1 ≤ K → dsum w d K % 2 ^ w = d 0
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [dsum, Nat.mod_eq_of_lt (hd 0)]
  | K + 2, _ => by
    rw [dsum, show w * (K + 1) = w + w * K by ring, pow_add, mul_comm (2 ^ w), ← mul_assoc,
      Nat.add_mul_mod_self_right]
    exact dsum_mod w d hd (K + 1) (by omega)

/-- **positive constant coefficient and nonnegative coefficients from one evaluation**: the value is > 0 -/
theorem kron_pos (S w : Nat) (hS : 0 < S) (hw : 1 ≤ w) (p : Poly) (hbox : BoxOK S p)
    (hH : normA p < 2 ^ (w - 1)) (hchk : kronPos S w (evalZ (Xk S w) p) = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < Poly.eval x p := by
  have hidx : ∀ t ∈ p, idx S t.2 < S ^ 4 := fun t ht => idx_lt S t.2 (hbox t ht).2
  set K := S ^ 4
  set c := coefI S p
  have hc : ∀ i, |(c i : ℝ)| < 2 ^ (w - 1) := fun i =>
    lt_of_le_of_lt (coefI_abs S p i) (by exact_mod_cast hH)
  have hcZ : ∀ i, |c i| < 2 ^ (w - 1) := fun i => by
    have := hc i; rw [← Int.cast_abs] at this; exact_mod_cast this
  -- digits
  set d : Nat → Nat := fun i => (c i + 2 ^ (w - 1)).toNat
  have hdZ : ∀ i, (d i : Int) = c i + 2 ^ (w - 1) := fun i => by
    have := abs_lt.1 (hcZ i); simp only [d]; rw [Int.toNat_of_nonneg (by linarith)]
  have hw2 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd : ∀ i, d i < 2 ^ w := fun i => by
    have h1 := hdZ i; have h2 := (abs_lt.1 (hcZ i)).2
    have : (d i : Int) < 2 ^ w := by rw [h1, hw2]; linarith
    exact_mod_cast this
  -- the value at the Kronecker point
  have hval : (evalZ (Xk S w) p : ℝ) = ∑ i ∈ Finset.range K, (c i : ℝ) * 2 ^ (w * i) := by
    rw [evalZ_cast]
    exact eval_group S (fun i => 2 ^ (w * i)) _ p hidx (fun t ht => monoEval_Xk S w t.2 (hbox t ht).1)
  have hdsum : ∀ (f : Nat → Nat) (n : Nat), (dsum w f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) * 2 ^ (w * i) := by
    intro f n; induction n with
    | zero => simp [dsum]
    | succ n ih => rw [dsum, Finset.sum_range_succ, ← ih]; push_cast; ring
  have hoff : (offN S w : ℝ) = ∑ i ∈ Finset.range K, (2 : ℝ) ^ (w - 1) * 2 ^ (w * i) := by
    rw [offN, ← dsum_const w hw, hdsum]; push_cast; rfl
  have hsum : ((evalZ (Xk S w) p + offN S w : Int) : ℝ) = (dsum w d K : ℝ) := by
    push_cast; rw [hval, hoff, hdsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := hdZ i
    have : ((d i : Int) : ℝ) = (c i : ℝ) + 2 ^ (w - 1) := by rw [this]; push_cast; ring
    rw [show ((d i : ℕ) : ℝ) = ((d i : Int) : ℝ) by push_cast; rfl, this]; ring
  have hsumZ : evalZ (Xk S w) p + offN S w = (dsum w d K : Int) := by exact_mod_cast hsum
  -- the check gives the top bits and the constant digit
  simp only [kronPos, kronOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rw [hsumZ, Int.toNat_natCast, offN, ← dsum_const w hw] at hchk
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [dsum_mod w d hd K hK] at hchk
  have hc0 : 1 ≤ c 0 := by
    have h1 := hdZ 0; have h2 : (2 ^ (w - 1) : Int) < d 0 := by exact_mod_cast hchk.2
    linarith
  have htop := top_bits w hw d hd K hchk.1.2
  have hcnn : ∀ i < K, 0 ≤ c i := fun i hi => by
    have h1 := hdZ i; have h2 : (2 ^ (w - 1) : Int) ≤ d i := by exact_mod_cast htop i hi
    linarith
  -- the value at x
  rw [eval_group S (mval S x) x p hidx (fun t ht => monoEval_idx S hS x t.2 (hbox t ht).1 (hbox t ht).2)]
  have hterm : ∀ i ∈ Finset.range K, 0 ≤ (c i : ℝ) * mval S x i := fun i hi =>
    mul_nonneg (by exact_mod_cast hcnn i (Finset.mem_range.1 hi)) (mval_nonneg S x hx i)
  have h0 := Finset.single_le_sum hterm (Finset.mem_range.2 (show 0 < K by omega))
  have hm0 : mval S x 0 = 1 := by simp [mval]
  rw [hm0, mul_one] at h0
  have : (1 : ℝ) ≤ c 0 := by exact_mod_cast hc0
  linarith

end EL.Kron
