/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, the chain letters of the rise (nine maps per block).

  The rise of a dead prefix by one of the letters `CL` is a step of the chains: with o the other coordinate, y₁ the
  coordinate of the block, A = Am τ t, B = Ap τ t, R = X_j (Z_j + 1),
      y' ≤ (n + 1) A L + R - |p|,   -y' ≤ ((n + 1) B + n) L + R - |p|.
-/
import EnzymeLoadingLean.S135RiseDef

namespace EL.S135

/-- the lead, the side entry and y' of the nine chain letters: n, z = W + 1, y₁ (own), o (other) -/
def CL (k : Nat) (n z y o : ℝ) : ℝ × ℝ × ℝ :=
  match k with
  | 0 => (z + n + (n + 1) * o, (n + 1) * y, -((n + 1) * z * y))
  | 1 => (z + (n + 1) * o, n + (n + 1) * y, -(n * z) - (n + 1) * z * y)
  | 2 => (z + n + (n + 1) * o, (n + 1) * y, -(n * (z + n + (n + 1) * o)) - (n + 1) * (z + n) * y)
  | 3 => (z + (n + 1) * o, n + (n + 1) * y, -((n + 1) * z * y) + n * (n + (n + 1) * y) + n * (n + 1) * o)
  | 4 => (z + o, y, -(n * (z + o)) - (n + 1) * z * y)
  | 5 => (z + o, y, -((n + 1) * z * y) + n * y)
  | 6 => (z - (n - 1) * o, -n - (n - 1) * y, -(z * y) + n * (z - (n - 1) * o) + n * (-n - (n - 1) * y) - n * o)
  | 7 => (z + o, y, -(z * y) + n * (z + o) + n * y)
  | _ => (z + n + o, -n + y, n * z - z * y)

section
variable (n X Z z A B D y o R : ℝ) (hn : 1 ≤ n) (hX : 2 ≤ X) (hZ : 1 ≤ Z) (hXZ : X ≤ 3 * Z) (hz : 4 * ((n + 1) * X) ≤ z)
  (hA : 1 ≤ A) (hB : 1 ≤ B) (hAX : A ≤ X) (hBX : B ≤ X) (hDB : 0 ≤ D - B) (hDX : D - B ≤ X) (hBD : B * (D - B) ≤ X * Z)
  (y1 : -A ≤ y) (y2 : y ≤ B) (o1 : -X ≤ o) (o2 : o ≤ X) (yo : y - o ≤ D) (yos : -(y + o) ≤ X) (yX : -X ≤ y)
  (hR : (y ≤ X ∧ D - B ≤ Z ∧ R = (n + 1) ^ 2 * (X * Z) + (n + 1) * X + n * (n + 1) * Z + n) ∨
    (y ≤ X - 1 ∧ R = (n + 1) ^ 2 * (X * Z) + (n + 1) ^ 2 * X))
include hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR

theorem R_big : (n + 1) ^ 2 * (X * Z) + (n + 1) * X + n ≤ R := by
  have a0 : 0 ≤ n * (n + 1) * Z := by positivity
  rcases hR with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
  · linarith
  · have : n * 2 ≤ n * X := mul_le_mul_of_nonneg_left hX (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ n * X) (by linarith : (0 : ℝ) ≤ n - 1)]

/-- |p| ≤ (n + 1) X + n, and with the parity -/
theorem P_big : |n + (n + 1) * y| + ((n + 1) ^ 2 * (X * Z) + n * (n + 1) * (D - B)) ≤ R ∧
    |(n + 1) * y| ≤ (n + 1) * X ∧ |y| ≤ X := by
  have hn1 : 0 ≤ n + 1 := by linarith
  have a1 := mul_le_mul_of_nonneg_left yX hn1
  have hyX : y ≤ X := by rcases hR with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have a2 := mul_le_mul_of_nonneg_left hyX hn1
  refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hnn : 0 ≤ n * (n + 1) := by nlinarith
  rcases hR with ⟨h, h', rfl⟩ | ⟨h, rfl⟩
  · have a3 := mul_le_mul_of_nonneg_left h' hnn
    have : |n + (n + 1) * y| ≤ n + (n + 1) * X := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · have a3 := mul_le_mul_of_nonneg_left hDX hnn
    have a4 := mul_le_mul_of_nonneg_left h hn1
    have : |n + (n + 1) * y| ≤ (n + 1) * X := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [show (n + 1) ^ 2 * X = n * (n + 1) * X + (n + 1) * X by ring]

/-- the core of the lower bound (o ≤ 0) -/
theorem core_lo (ho : o ≤ 0) : |n + (n + 1) * y| ≤ (n + 1) * z * (B - y) + ((n + 1) * B + n) * ((n + 1) * o) + R := by
  obtain ⟨hP, -, -⟩ := P_big n X Z z A B D y o R hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR
  have hn1 : 0 ≤ n + 1 := by linarith
  have hs : 0 ≤ B - y := by linarith
  have hK : 0 ≤ ((n + 1) * B + n) * (n + 1) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (by linarith : -o ≤ (D - B) + (B - y)) hK
  have b2 := mul_le_mul_of_nonneg_left hBD (by positivity : 0 ≤ (n + 1) ^ 2)
  have b3 : ((n + 1) * B + n) * (n + 1) ≤ (n + 1) * z := by
    have : (n + 1) * B + n ≤ z := by nlinarith [mul_le_mul_of_nonneg_left hBX hn1]
    nlinarith
  have b4 := mul_le_mul_of_nonneg_right b3 hs
  nlinarith

/-- the core of the upper bound -/
theorem core_up : (n + 1) * X + n ≤ (n + 1) * z * (y + A) + (n + 1) * A * ((n + 1) * o) + R := by
  have hRb := R_big n X Z z A B D y o R hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR
  have hn1 : 0 ≤ n + 1 := by linarith
  have hs : 0 ≤ y + A := by linarith
  have hK : 0 ≤ (n + 1) * A * (n + 1) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (by linarith : -o ≤ (X - A) + (y + A)) hK
  have b2 : A * (X - A) ≤ X * Z := by
    nlinarith [sq_nonneg (X - 2 * A), mul_le_mul_of_nonneg_left hXZ (by linarith : 0 ≤ X)]
  have b2' := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (n + 1) ^ 2)
  have b3 : (n + 1) * A * (n + 1) ≤ (n + 1) * z := by
    have : (n + 1) * A ≤ z := by nlinarith [mul_le_mul_of_nonneg_left hAX hn1]
    nlinarith
  have b4 := mul_le_mul_of_nonneg_right b3 hs
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **the chain letters** -/
theorem CL_step (k : Nat) : (CL k n z y o).2.2 ≤ (n + 1) * A * (CL k n z y o).1 + R - |(CL k n z y o).2.1| ∧
    -(CL k n z y o).2.2 ≤ ((n + 1) * B + n) * (CL k n z y o).1 + R - |(CL k n z y o).2.1| := by
  have hRb := R_big n X Z z A B D y o R hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR
  obtain ⟨hP, hP1, hP2⟩ := P_big n X Z z A B D y o R hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR
  have hup := core_up n X Z z A B D y o R hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR
  have hn1 : 0 ≤ n + 1 := by linarith
  have hz0 : 0 ≤ z := by nlinarith
  have hXZ0 : 0 ≤ (n + 1) ^ 2 * (X * Z) := by positivity
  have hPn : |n + (n + 1) * y| ≤ (n + 1) * X + n := by
    rw [abs_le] at hP1 ⊢; constructor <;> linarith [hP1.1, hP1.2]
  have hKB : 0 ≤ (n + 1) * B + n := by positivity
  have hKA : 0 ≤ (n + 1) * A := by positivity
  have hy' : 0 ≤ (n + 1) * z * (B - y) := mul_nonneg (mul_nonneg hn1 hz0) (by linarith)
  have hya : 0 ≤ (n + 1) * z * (y + A) := mul_nonneg (mul_nonneg hn1 hz0) (by linarith)
  -- the lower core for both signs of o
  have hlo : |n + (n + 1) * y| ≤ (n + 1) * z * (B - y) + ((n + 1) * B + n) * ((n + 1) * min o 0) + R := by
    rcases le_total o 0 with h | h
    · rw [min_eq_left h]
      exact core_lo n X Z z A B D y o R hn hX hZ hXZ hz hA hB hAX hBX hDB hDX hBD y1 y2 o1 o2 yo yos yX hR h
    · rw [min_eq_right h]; simp only [mul_zero, add_zero]; linarith
  have hmin : ((n + 1) * B + n) * ((n + 1) * min o 0) ≤ ((n + 1) * B + n) * ((n + 1) * o) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hn1) hKB
  have hm0 : min o 0 ≤ 0 := min_le_right _ _
  have hmo : min o 0 ≤ o := min_le_left _ _
  -- weaker multiples of o
  have w1 : ((n + 1) * B + n) * ((n + 1) * min o 0) ≤ (n + 1) * B * ((n + 1) * o) := by
    have q1 : (n + 1) * B * ((n + 1) * min o 0) ≤ (n + 1) * B * ((n + 1) * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmo hn1) (by positivity)
    have q2 : n * ((n + 1) * min o 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hn1 hm0)
    linarith
  have w2 : ((n + 1) * B + n) * ((n + 1) * min o 0) ≤ ((n + 1) * B + n) * o := by
    refine mul_le_mul_of_nonneg_left ?_ hKB
    have : n * min o 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hm0
    linarith
  have w3 : ((n + 1) * B + n) * ((n + 1) * min o 0) ≤ (n + 1) * B * o := by
    have q1 : (n + 1) * B * min o 0 ≤ (n + 1) * B * o := mul_le_mul_of_nonneg_left hmo (by positivity)
    have q2 : n * ((n + 1) * min o 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hn1 hm0)
    have q3 : n * ((n + 1) * B * min o 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0)
    linarith
  have up2 : (n + 1) * X + n ≤ (n + 1) * z * (y + A) + (n + 1) * A * o + R := by
    rcases le_total o 0 with h | h
    · have : n * ((n + 1) * A * o) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hKA h)
      linarith
    · have : 0 ≤ (n + 1) * A * o := mul_nonneg hKA h
      linarith
  have hnz : 0 ≤ n * z := mul_nonneg (by linarith) hz0
  have hzX : n * (4 * ((n + 1) * X)) ≤ n * z := mul_le_mul_of_nonneg_left hz (by linarith)
  have hnX : 0 ≤ n * X := by positivity
  have hnnX : 0 ≤ n * (n * X) := by positivity
  have hno : -(n * X) ≤ n * o := by have := mul_le_mul_of_nonneg_left o1 (by linarith : 0 ≤ n); linarith
  have hno2 : n * o ≤ n * X := mul_le_mul_of_nonneg_left o2 (by linarith)
  have hnno : -(n * (n * X)) ≤ n * (n * o) := by have := mul_le_mul_of_nonneg_left hno (by linarith : 0 ≤ n); linarith
  have hny : -(n * X) ≤ n * y := by have := mul_le_mul_of_nonneg_left yX (by linarith : 0 ≤ n); linarith
  have hyX : y ≤ X := by linarith
  have hny2 : n * y ≤ n * X := mul_le_mul_of_nonneg_left hyX (by linarith)
  have hnny : -(n * (n * X)) ≤ n * (n * y) := by have := mul_le_mul_of_nonneg_left hny (by linarith : 0 ≤ n); linarith
  have hnny2 : n * (n * y) ≤ n * (n * X) := mul_le_mul_of_nonneg_left hny2 (by linarith)
  have hnn : 0 ≤ n * n := by positivity
  have hnX2 : 2 * n ≤ n * X := by have := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ n); linarith
  have hnnX2 : 2 * (n * n) ≤ n * (n * X) := by have := mul_le_mul_of_nonneg_left hnX2 (by linarith : 0 ≤ n); linarith
  -- a lower core with the weaker lead z + o
  have hm1 : 0 ≤ n - 1 := by linarith
  have hA0 : 0 ≤ A - 1 := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hXZ1 : X ≤ X * Z := by have := mul_le_mul_of_nonneg_left hZ (by linarith : 0 ≤ X); linarith
  have hR2 : (n + 1) ^ 2 * X ≤ (n + 1) ^ 2 * (X * Z) := mul_le_mul_of_nonneg_left hXZ1 (by positivity)
  have hzA : (A - 1) * n * (4 * ((n + 1) * X)) ≤ (A - 1) * n * z := mul_le_mul_of_nonneg_left hz (by positivity)
  have hzB : B * n * (4 * ((n + 1) * X)) ≤ B * n * z := mul_le_mul_of_nonneg_left hz (by positivity)
  have hza : 0 ≤ z * (y + A) := mul_nonneg hz0 (by linarith)
  have hzb : 0 ≤ z * (B - y) := mul_nonneg hz0 (by linarith)
  have Ko : ∀ K : ℝ, 0 ≤ K → -(K * X) ≤ K * o ∧ K * o ≤ K * X := fun K hK =>
    ⟨by have := mul_le_mul_of_nonneg_left o1 hK; linarith, mul_le_mul_of_nonneg_left o2 hK⟩
  have hzo : 0 ≤ n * (z + o) := by
    refine mul_nonneg (by linarith) ?_
    have : 0 ≤ n * X := hnX
    linarith
  have lo2 : |y| ≤ (n + 1) * z * (B - y) + (n + 1) * B * o + R := by
    have hs : 0 ≤ B - y := by linarith
    have hK : 0 ≤ (n + 1) * B := by positivity
    have b1 := mul_le_mul_of_nonneg_left (by linarith : -o ≤ (D - B) + (B - y)) hK
    have b2 := mul_le_mul_of_nonneg_left hBD hn1
    have b3 : (n + 1) * B ≤ (n + 1) * z := mul_le_mul_of_nonneg_left (by linarith) hn1
    have b4 := mul_le_mul_of_nonneg_right b3 hs
    have b5 : 0 ≤ n * (n + 1) * (X * Z) := by positivity
    linarith
  match k with
  | 0 =>
    simp only [CL]
    constructor
    · have : 0 ≤ (n + 1) * A * n := by positivity
      linarith
    · have q := abs_nonneg (n + (n + 1) * y)
      have : 0 ≤ ((n + 1) * B + n) * n := by positivity
      have e : |(n + 1) * y| ≤ |n + (n + 1) * y| + n := by
        have := abs_sub (n + (n + 1) * y) n
        rw [show n + (n + 1) * y - n = (n + 1) * y by ring, abs_of_nonneg (by linarith : 0 ≤ n)] at this; exact this
      linarith
  | 1 =>
    simp only [CL]
    constructor <;> linarith
  | 2 =>
    simp only [CL]
    have e : |(n + 1) * y| ≤ |n + (n + 1) * y| + n := by
      have := abs_sub (n + (n + 1) * y) n
      rw [show n + (n + 1) * y - n = (n + 1) * y by ring, abs_of_nonneg (by linarith : 0 ≤ n)] at this; exact this
    have q1 : 0 ≤ (n + 1) * n * (B - y) := mul_nonneg (by positivity) (by linarith)
    have q2 : 0 ≤ (n + 1) * n * (y + A) := mul_nonneg (by positivity) (by linarith)
    constructor
    · linarith
    · rcases le_total 0 y with h | h
      · have e' : |(n + 1) * y| ≤ |n + (n + 1) * y| := by
          have := mul_nonneg hn1 h
          rw [abs_of_nonneg this, abs_of_nonneg (by linarith)]; linarith
        linarith
      · have q3 : (n + 1) * n * 1 ≤ (n + 1) * n * (B - y) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
  | 3 =>
    simp only [CL]
    constructor
    · rcases le_total (n + (n + 1) * y) 0 with h | h
      · have h' : n * (n + (n + 1) * y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
        rcases le_total o 0 with g | g
        · have : n * (n + 1) * o ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) g
          linarith
        · have : 0 ≤ (n + 1) * ((n + 1) * A - n) * o := mul_nonneg (mul_nonneg hn1 (by nlinarith)) g
          linarith
      · rw [abs_of_nonneg h]
        have p1 : (n + 1) * (n + (n + 1) * y) ≤ (n + 1) * ((n + 1) * (y + A)) := by
          refine mul_le_mul_of_nonneg_left ?_ hn1
          have := mul_le_mul_of_nonneg_left hA hn1; linarith
        have hs : 0 ≤ y + A := by linarith
        have hK : 0 ≤ (n + 1) * A * (n + 1) := by positivity
        have b3 : (n + 1) * A * (n + 1) + (n + 1) * (n + 1) ≤ (n + 1) * z := by
          have : (n + 1) * A + (n + 1) ≤ z := by linarith [mul_le_mul_of_nonneg_left hAX hn1, mul_le_mul_of_nonneg_left hX hn1]
          linarith [mul_le_mul_of_nonneg_left this hn1]
        have b4 := mul_le_mul_of_nonneg_right b3 hs
        rcases le_total o 0 with g | g
        · have b1 := mul_le_mul_of_nonneg_left (by linarith : -o ≤ (X - A) + (y + A)) hK
          have b2 : A * (X - A) ≤ X * Z := by
            nlinarith [sq_nonneg (X - 2 * A), mul_le_mul_of_nonneg_left hXZ (by linarith : 0 ≤ X)]
          have b2' := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (n + 1) ^ 2)
          have : n * (n + 1) * o ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) g
          have hXp := mul_nonneg hn1 (by linarith : 0 ≤ X)
          linarith
        · have : 0 ≤ (n + 1) * ((n + 1) * A - n) * o := mul_nonneg (mul_nonneg hn1 (by nlinarith)) g
          have q : 0 ≤ (n + 1) * A * (n + 1) * (y + A) := mul_nonneg hK hs
          have hXp := mul_nonneg hn1 (by linarith : 0 ≤ X)
          linarith
    · linarith
  | 4 =>
    simp only [CL]
    constructor
    · linarith
    · linarith [lo2]
  | 5 =>
    simp only [CL]
    constructor
    · have t : |y| + n * y ≤ (n + 1) * X := by linarith
      rcases le_total o 0 with h | h <;> linarith
    · linarith [lo2]
  | 6 =>
    simp only [CL]
    have t : |-n - (n - 1) * y| + n * (-n - (n - 1) * y) ≤ (n + 1) * ((n - 1) * X) + n := by
      have h1 := mul_le_mul_of_nonneg_left yX hm1
      have h2 := mul_le_mul_of_nonneg_left hyX hm1
      have h3 := mul_nonneg hm1 (by linarith : 0 ≤ X)
      have h3' := mul_nonneg (by linarith : 0 ≤ n) h3
      rcases le_total (-n - (n - 1) * y) 0 with h | h
      · rw [abs_of_nonpos h]
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ n) h
        linarith
      · rw [abs_of_nonneg h]
        have := mul_le_mul_of_nonneg_left (by linarith : -n - (n - 1) * y ≤ (n - 1) * X - n) (by linarith : 0 ≤ n)
        linarith
    have t' : |-n - (n - 1) * y| - n * (-n - (n - 1) * y) ≤ (n + 1) * ((n - 1) * X + n) := by
      have h1 := mul_le_mul_of_nonneg_left yX hm1
      have h2 := mul_le_mul_of_nonneg_left hyX hm1
      have h3 := mul_nonneg hm1 (by linarith : 0 ≤ X)
      have h3' := mul_nonneg (by linarith : 0 ≤ n) h3
      rcases le_total (-n - (n - 1) * y) 0 with h | h
      · rw [abs_of_nonpos h]
        have := mul_le_mul_of_nonneg_left (by linarith : -(-n - (n - 1) * y) ≤ (n - 1) * X + n) (by linarith : 0 ≤ n)
        linarith
      · rw [abs_of_nonneg h]
        have := mul_nonneg (by linarith : 0 ≤ n) h
        linarith
    have u1 := Ko ((A - 1) * (n + 1) * (n - 1)) (mul_nonneg (mul_nonneg hA0 hn1) hm1)
    have u2 := Ko (B * (n + 1) * (n - 1)) (mul_nonneg (mul_nonneg hB0 hn1) hm1)
    have u3 := Ko (n * (n - 1)) (mul_nonneg (by linarith) hm1)
    have v1 : 0 ≤ (A - 1) * (n + 1) * (3 * n + 1) * X := by positivity
    have v2 : 0 ≤ B * (n + 1) * (3 * n + 1) * X := by positivity
    constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2]
  | 7 =>
    simp only [CL]
    have u1 := Ko ((A - 1) * (n + 1)) (mul_nonneg hA0 hn1)
    have u2 := Ko (B * (n + 1)) (mul_nonneg hB0 hn1)
    have v1 : 0 ≤ (A - 1) * (n + 1) * (4 * n - 1) * X :=
      mul_nonneg (mul_nonneg (mul_nonneg hA0 hn1) (by linarith)) (by linarith)
    have v2 : 0 ≤ B * (n + 1) * (4 * n - 1) * X :=
      mul_nonneg (mul_nonneg (mul_nonneg hB0 hn1) (by linarith)) (by linarith)
    constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]
  | (k + 8) =>
    simp only [CL]
    have t : |-n + y| ≤ n + X := by
      have := abs_le.1 hP2; rw [abs_le]; constructor <;> linarith
    have u1 := Ko ((A - 1) * (n + 1)) (mul_nonneg hA0 hn1)
    have u2 := Ko (B * (n + 1)) (mul_nonneg hB0 hn1)
    have v1 : 0 ≤ (A - 1) * (n + 1) * (4 * n - 1) * X :=
      mul_nonneg (mul_nonneg (mul_nonneg hA0 hn1) (by linarith)) (by linarith)
    have v2 : 0 ≤ B * (n + 1) * (4 * n - 1) * X :=
      mul_nonneg (mul_nonneg (mul_nonneg hB0 hn1) (by linarith)) (by linarith)
    have v3 : 0 ≤ (n + 1) * A * n := by positivity
    have v4 : 0 ≤ ((n + 1) * B + n) * n := by positivity
    constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]
end

end EL.S135
