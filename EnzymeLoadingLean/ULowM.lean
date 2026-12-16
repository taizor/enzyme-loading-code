/-
  Phase 11 (B): the multiplier low-dimensional certifier for U parts.

  Region (strengthened, 5 nonnegative variables B, C, E, F, V = variables 0..4):
    b = 1 + B, c = 1 + C, X − Π = 1 + E, R = 2Π − 2 − X = 1 + E + F, Π = (1 + E) + (1 + E + F) + 2, X = Π + 1 + E,
    Z = R + 1, W = 2bΠ + bcX − 1 + V.
  On the actual path at the cut t = m + 1 this point has nonnegative coordinates: `Xq_one` (E ≥ 0), `Zhalf` (F ≥ 0),
  `W_link` (V ≥ 0).

  For every case (par, s₁, s₂, big) of the 8 pieces (`pieceBnd`, `pieceCons`, PREM-SIDED, DIAG) the target is
    p = s_f − pieceBnd(−s₁, −s₂, X, Z, Π, par, s₁, s₂, big)
  and the constraints g_j ≥ 0 are the three piece constraints and the parity forms (`bL_even` / `bL_odd`, `W_link_odd`).
  **Sign convention (MULTIPLIER-SIGN-SOUNDNESS):** a certificate (D, [(I_k, λ_k)]) is accepted when D > 0, every index in
  every I_k is a valid constraint index, every λ_k has nonnegative coefficients and
    r = D·p − Σ_k λ_k · Π_{i ∈ I_k} g_i
  has nonnegative coefficients.  Then D·p = r + Σ λ_k Π g ≥ 0, hence p ≥ 0 (`certOK_sound`).  A test of p + Σ λ g ≥ 0
  is not accepted.
  `C1U_of_uM`: a class whose 16 cases are all certified satisfies `EL.S88Asm.C1U` on every actual path with W ≥ W*.
-/
import EnzymeLoadingLean.ULowDom

namespace EL.ULowM
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm EL.ULow EL.ULowDom

/-! ### polynomials of the region -/

def one : Poly := pc_ 1
def neg (p : Poly) : Poly := Poly.mul (pc_ (-1)) p
def sub (p q : Poly) : Poly := merge p (neg q)

def mB : Poly := [(1, []), (1, [1])]
def mC : Poly := [(1, []), (1, [0, 1])]
def mXq : Poly := [(1, []), (1, [0, 0, 1])]
def mR : Poly := [(1, []), (1, [0, 0, 0, 1]), (1, [0, 0, 1])]
def mP : Poly := merge (merge mXq mR) (pc_ 2)
def mX : Poly := merge mP mXq
def mZ : Poly := merge mR one
def mW : Poly := merge (merge (merge (Poly.mul (pc_ 2) (Poly.mul mB mP)) (Poly.mul (Poly.mul mB mC) mX)) (pc_ (-1)))
  [(1, [0, 0, 0, 0, 1])]

def toM (p : KPoly) : Poly :=
  p.foldr (fun t acc => merge (Poly.mul (pc_ t.1)
    (Poly.mul (powP mB (dig t.2 0)) (Poly.mul (powP mC (dig t.2 1)) (powP mW (dig t.2 2))))) acc) []

theorem eval_neg (y : Nat → ℝ) (p : Poly) : Poly.eval y (neg p) = - Poly.eval y p := by
  simp [neg, Poly.eval_mul, eval_pc]
theorem eval_sub (y : Nat → ℝ) (p q : Poly) : Poly.eval y (sub p q) = Poly.eval y p - Poly.eval y q := by
  simp [sub, Poly.eval_merge, eval_neg]; ring
theorem eval_one (y : Nat → ℝ) : Poly.eval y one = 1 := eval_pc y 1

noncomputable def yM (b c P X W : ℝ) : Nat → ℝ := fun i =>
  if i = 0 then b - 1 else if i = 1 then c - 1 else if i = 2 then X - P - 1 else if i = 3 then 3 * P - 2 - 2 * X else
  if i = 4 then W + 1 - 2 * b * P - b * c * X else 0

theorem yM_vals (b c P X W : ℝ) :
    Poly.eval (yM b c P X W) mB = b ∧ Poly.eval (yM b c P X W) mC = c ∧ Poly.eval (yM b c P X W) mP = P ∧
      Poly.eval (yM b c P X W) mX = X ∧ Poly.eval (yM b c P X W) mZ = 2 * P - 1 - X ∧
      Poly.eval (yM b c P X W) mW = W := by
  have eP : Poly.eval (yM b c P X W) mP = P := by
    simp [mP, mXq, mR, Poly.eval_merge, eval_pc, Poly.eval, monoEval, yM]; ring
  have eB : Poly.eval (yM b c P X W) mB = b := by simp [mB, Poly.eval, monoEval, yM]
  have eC : Poly.eval (yM b c P X W) mC = c := by simp [mC, Poly.eval, monoEval, yM]
  have eX : Poly.eval (yM b c P X W) mX = X := by
    simp only [mX, Poly.eval_merge, eP]; simp [mXq, Poly.eval, monoEval, yM]
  refine ⟨eB, eC, eP, eX, ?_, ?_⟩
  · simp [mZ, mR, one, Poly.eval_merge, eval_pc, Poly.eval, monoEval, yM]; ring
  · simp only [mW, Poly.eval_merge, Poly.eval_mul, eval_pc, eP, eB, eC, eX]
    simp [Poly.eval, monoEval, yM]; ring

theorem toM_sound (b c P X W : ℝ) (p : KPoly) (hp : PG S3 14 p) :
    Poly.eval (yM b c P X W) (toM p) = kEval (tv b c W) p := by
  obtain ⟨eB, eC, -, -, -, eW⟩ := yM_vals b c P X W
  induction p with
  | nil => simp [toM, Poly.eval, kEval_nil]
  | cons t p ih =>
    have hp' : PG S3 14 p := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    simp only [toM, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, ih hp', kEval_cons, keyEval_tv b c W 14 t.2 (hp t List.mem_cons_self)]
    simp only [Poly.eval_mul, eval_pc, eval_powP, eB, eC, eW]; ring

theorem yM_nonneg (b c P X W : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hXq : 1 ≤ X - P) (hZ : 0 ≤ 3 * P - 2 - 2 * X)
    (hW : 2 * b * P + b * c * X ≤ W + 1) : ∀ i, 0 ≤ yM b c P X W i := by
  intro i; unfold yM; split_ifs <;> linarith

/-! ### the pieces as polynomials -/

def pbP (d1 d2 : Poly) (par s1 s2 big : Bool) : Poly × List Poly :=
  let m1 := if s1 then d1 else neg d1
  let m2 := if s2 then d2 else neg d2
  let M := if big then m2 else m1
  let m := if big then m1 else m2
  (if s1 != s2 then
    (if (if par then !(if big then s2 else s1) else (if big then s2 else s1)) then merge (Poly.mul mX M) (Poly.mul mZ m)
     else merge (Poly.mul (sub mX one) M) (Poly.mul (merge mZ one) m))
   else merge (Poly.mul (sub M m) (if (if par then !s1 else s1) then mX else sub mX one)) (Poly.mul m (sub mP one)),
   [m1, m2, sub M m])

theorem pbP_eval (y : Nat → ℝ) (d1 d2 : Poly) (par s1 s2 big : Bool) :
    Poly.eval y (pbP d1 d2 par s1 s2 big).1 = pieceBnd (Poly.eval y d1) (Poly.eval y d2) (Poly.eval y mX)
      (Poly.eval y mZ) (Poly.eval y mP) par s1 s2 big ∧
    (pbP d1 d2 par s1 s2 big).2.map (Poly.eval y) = pieceCons (Poly.eval y d1) (Poly.eval y d2) s1 s2 big := by
  cases par <;> cases s1 <;> cases s2 <;> cases big <;>
    simp [pbP, pieceBnd, pieceCons, Poly.eval_merge, Poly.eval_mul, eval_sub, eval_neg, eval_one] <;> ring

/-- the parity forms (par = [m + 1 odd]) -/
def extras (par : Bool) : List Poly :=
  if par then [sub (merge mW one) (merge (merge (Poly.mul mC (Poly.mul (merge mB one) mX)) mZ) mC)]
  else [sub (merge mW one) (merge (Poly.mul (Poly.mul (merge mC one) (merge mB one)) mZ)
          (Poly.mul mC (merge (Poly.mul (pc_ 2) (merge (Poly.mul (merge mB one) (sub mX mP)) mB)) one))),
        sub (merge mW one) (merge (merge (Poly.mul (pc_ 2) (Poly.mul mB mP)) (Poly.mul (Poly.mul mB mC) mX))
          (Poly.mul mB mC))]

/-! ### certificates -/

def prodG (gs : List Poly) (ix : List Nat) : Poly := ix.foldr (fun i acc => Poly.mul (gs.getD i []) acc) one

def certSum (gs : List Poly) (cert : List (List Nat × Poly)) : Poly :=
  cert.foldr (fun q acc => merge (Poly.mul q.2 (prodG gs q.1)) acc) []

def certOK (p : Poly) (gs : List Poly) (D : Nat) (cert : List (List Nat × Poly)) : Bool :=
  decide (0 < D) && cert.all (fun q => q.1.all (fun i => decide (i < gs.length)) && allNonneg q.2) &&
    allNonneg (sub (Poly.mul (pc_ (D : Int)) p) (certSum gs cert))

theorem prodG_nonneg (y : Nat → ℝ) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ Poly.eval y g) :
    ∀ ix : List Nat, (∀ i ∈ ix, i < gs.length) → 0 ≤ Poly.eval y (prodG gs ix)
  | [], _ => by simp [prodG, eval_one]
  | i :: ix, h => by
    simp only [prodG, List.foldr_cons] at *
    rw [Poly.eval_mul]
    refine mul_nonneg ?_ (prodG_nonneg y gs hg ix (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    rw [List.getD_eq_getElem _ _ (h i List.mem_cons_self)]; exact hg _ (List.getElem_mem _)

theorem certSum_nonneg (y : Nat → ℝ) (hy : ∀ i, 0 ≤ y i) (gs : List Poly) (hg : ∀ g ∈ gs, 0 ≤ Poly.eval y g) :
    ∀ cert : List (List Nat × Poly), (∀ q ∈ cert, (∀ i ∈ q.1, i < gs.length) ∧ allNonneg q.2 = true) →
      0 ≤ Poly.eval y (certSum gs cert)
  | [], _ => by simp [certSum, Poly.eval]
  | q :: cert, h => by
    simp only [certSum, List.foldr_cons] at *
    rw [Poly.eval_merge, Poly.eval_mul]
    have h1 := h q List.mem_cons_self
    exact add_nonneg (mul_nonneg (Poly.eval_nonneg y hy _ h1.2) (prodG_nonneg y gs hg _ h1.1))
      (certSum_nonneg y hy gs hg cert (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))

/-- **MULTIPLIER-CERTIFICATE-SOUNDNESS**: D·p = r + Σ λ Π g with r, λ ≥ 0 coefficientwise, g ≥ 0, D > 0 ⇒ p ≥ 0 -/
theorem certOK_sound (y : Nat → ℝ) (hy : ∀ i, 0 ≤ y i) (p : Poly) (gs : List Poly)
    (hg : ∀ g ∈ gs, 0 ≤ Poly.eval y g) (D : Nat) (cert : List (List Nat × Poly)) (h : certOK p gs D cert = true) :
    0 ≤ Poly.eval y p := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hD, hc⟩, hr⟩ := h
  have hs := certSum_nonneg y hy gs hg cert (fun q hq => by
    have := hc q hq; exact ⟨this.1, this.2⟩)
  have hr' := Poly.eval_nonneg y hy _ hr
  rw [eval_sub, Poly.eval_mul, eval_pc] at hr'
  have hD' : (0 : ℝ) < (D : Int) := by exact_mod_cast hD
  have : 0 ≤ ((D : Int) : ℝ) * Poly.eval y p := by linarith
  exact (mul_nonneg_iff_of_pos_left hD').1 this

/-! ### the class test -/

def caseList : List (Bool × Bool × Bool × Bool) :=
  [(false, true, true, true), (false, true, true, false), (false, true, false, true), (false, true, false, false),
   (false, false, true, true), (false, false, true, false), (false, false, false, true), (false, false, false, false),
   (true, true, true, true), (true, true, true, false), (true, true, false, true), (true, true, false, false),
   (true, false, true, true), (true, false, true, false), (true, false, false, true), (true, false, false, false)]

theorem mem_caseList (par s1 s2 big : Bool) : (par, s1, s2, big) ∈ caseList := by
  cases par <;> cases s1 <;> cases s2 <;> cases big <;> simp [caseList]

/-- target and constraints of a case for the U part (s_f, s₁, s₂) -/
def caseTG (sf s1 s2 : KPoly) (key : Bool × Bool × Bool × Bool) : Poly × List Poly :=
  let pb := pbP (neg (toM s1)) (neg (toM s2)) key.1 key.2.1 key.2.2.1 key.2.2.2
  (sub (toM sf) pb.1, pb.2 ++ extras key.1)

def uMOK (sf s1 s2 : KPoly) (cs : List (Nat × List (List Nat × Poly))) : Bool :=
  cs.length == 16 && (caseList.zip cs).all (fun q => certOK (caseTG sf s1 s2 q.1).1 (caseTG sf s1 s2 q.1).2 q.2.1 q.2.2)

def uclsM (u : Nat) (cs : List (Nat × List (List Nat × Poly))) : Bool :=
  let q := gd TailData.uRepC u 0
  uMOK ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 []) cs

theorem uMOK_case (sf s1 s2 : KPoly) (cs : List (Nat × List (List Nat × Poly))) (h : uMOK sf s1 s2 cs = true)
    (key : Bool × Bool × Bool × Bool) (hk : key ∈ caseList) :
    ∃ D cert, certOK (caseTG sf s1 s2 key).1 (caseTG sf s1 s2 key).2 D cert = true := by
  simp only [uMOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  have hi' : i < cs.length := by rw [hl]; simpa [caseList] using hi
  have hz : (caseList.zip cs)[i]'(by simp [hi, hi']) ∈ caseList.zip cs := List.getElem_mem _
  have := ha _ hz
  simp only [List.getElem_zip] at this
  exact ⟨_, _, this⟩

/-- the parity forms are nonnegative at the region point of the actual path -/
theorem extras_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ g ∈ extras (decide (Odd (m + 1))),
      0 ≤ Poly.eval (yM (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W) g := by
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yM_vals (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W
  have hsum := XZ_sum n (m + 1)
  rcases Nat.even_or_odd m with hm | hm
  · have hp : decide (Odd (m + 1)) = true := by simp [hm.add_one]
    rw [hp]
    have := bL_even n hn m W hW hm
    intro g hg
    simp only [extras, if_true, List.mem_singleton] at hg
    subst hg
    simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eB, eC, eX, eZ, eW]
    have hZ : ZT n (m + 1) = 2 * PiT n (m + 1) - 1 - XT n (m + 1) := by linarith
    rw [hZ] at this; nlinarith
  · have hp : decide (Odd (m + 1)) = false := by simp [Nat.not_odd_iff_even.2 hm.add_one]
    rw [hp]
    have h1 := bL_odd n hn m W hW hm
    have h2 := W_link_odd n hn m W hW hm
    have hZ : ZT n (m + 1) = 2 * PiT n (m + 1) - 1 - XT n (m + 1) := by linarith
    rw [hZ] at h1
    intro g hg
    simp only [extras, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eZ, eP, eW]; push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eP, eW]; push_cast; nlinarith

/-- **C1U-MULTIPLIER-CONNECTION**: a class whose 16 cases are certified satisfies C1U on every actual path, W ≥ W* -/
theorem C1U_of_uM (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (hu : u < 1716) (cs : List (Nat × List (List Nat × Poly))) (h : uclsM u cs = true) : C1U n W m u := by
  intro y hy
  have hq : gd TailData.uRepC u 0 < 2907 := by
    have := List.all_eq_true.1 urep_lt u (List.mem_range.2 hu); simpa using this
  have hg := (ct_rep _ hq).2
  set q := gd TailData.uRepC u 0
  set b := n (m + 2); set c := n (m + 3)
  set X := XT n (m + 1); set P := PiT n (m + 1)
  have hsum := XZ_sum n (m + 1)
  have hZe : ZT n (m + 1) = 2 * P - 1 - X := by linarith
  have hXq := Xq_one n hn (m + 1) (by omega)
  have hZh := Zhalf n hn (m + 1)
  rw [hZe] at hZh
  have hy0 := yM_nonneg b c P X W (hn _) (hn _) hXq (by linarith) (W_link n hn m W hW)
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yM_vals b c P X W
  set Y := yM b c P X W
  set u1 := kEval (tv b c W) ((ct q).getD 1 []); set u2 := kEval (tv b c W) ((ct q).getD 2 [])
  set f := kEval (tv b c W) ((ct q).getD 0 [])
  have ef : Poly.eval Y (toM ((ct q).getD 0 [])) = f := toM_sound b c P X W _ (hg 0 (by norm_num))
  have e1 : Poly.eval Y (toM ((ct q).getD 1 [])) = u1 := toM_sound b c P X W _ (hg 1 (by norm_num))
  have e2 : Poly.eval Y (toM ((ct q).getD 2 [])) = u2 := toM_sound b c P X W _ (hg 2 (by norm_num))
  set d1 := -u1; set d2 := -u2
  set s1 := decide (0 ≤ d1); set s2 := decide (0 ≤ d2); set big := decide (|d1| ≤ |d2|)
  set par := decide (Odd (m + 1))
  have ea1 : (if s1 then d1 else -d1) = |d1| := by
    by_cases h' : 0 ≤ d1
    · simp [s1, h', abs_of_nonneg h']
    · simp [s1, h', abs_of_neg (not_le.1 h')]
  have ea2 : (if s2 then d2 else -d2) = |d2| := by
    by_cases h' : 0 ≤ d2
    · simp [s2, h', abs_of_nonneg h']
    · simp [s2, h', abs_of_neg (not_le.1 h')]
  have hc : ∀ x ∈ pieceCons d1 d2 s1 s2 big, 0 ≤ x := by
    simp only [pieceCons, ea1, ea2, List.mem_cons, List.mem_nil_iff, or_false]
    rintro x (rfl | rfl | rfl)
    · exact abs_nonneg _
    · exact abs_nonneg _
    · by_cases hb : |d1| ≤ |d2| <;> simp [big, hb] <;> linarith
  obtain ⟨D, cert, hcert⟩ := uMOK_case _ _ _ cs h (par, s1, s2, big) (mem_caseList _ _ _ _)
  have hpe := pbP_eval Y (neg (toM ((ct q).getD 1 []))) (neg (toM ((ct q).getD 2 []))) par s1 s2 big
  rw [eval_neg, eval_neg, e1, e2, eX, eZ, eP] at hpe
  have hgs : ∀ g ∈ (caseTG ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 []) (par, s1, s2, big)).2,
      0 ≤ Poly.eval Y g := by
    intro g hgm
    simp only [caseTG, List.mem_append] at hgm
    rcases hgm with hgm | hgm
    · have hm' : Poly.eval Y g ∈ (pbP (neg (toM ((ct q).getD 1 []))) (neg (toM ((ct q).getD 2 []))) par s1 s2 big).2.map
          (Poly.eval Y) := List.mem_map.2 ⟨g, hgm, rfl⟩
      rw [hpe.2] at hm'
      exact hc _ hm'
    · exact extras_nonneg n hn m W hW g hgm
  have hp := certOK_sound Y hy0 _ _ hgs D cert hcert
  simp only [caseTG, eval_sub, ef, hpe.1] at hp
  have hpb := piece_bound n hn (m + 1) d1 d2 s1 s2 big hc
  rw [hZe] at hpb
  have hle := le_h (Ht n (m + 1)) (Ht_ne n _) (d1, d2) y (by rw [← Horig_eq n W]; exact hy)
  unfold hT at hpb
  unfold ip at hle; simp only at hle
  simp only [d1, d2] at hle
  linarith

end EL.ULowM
