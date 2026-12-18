/-
  Phase 11 (continued): the multiplier certifier on a parameterized region (split subdomains, base4).

  A spec s = (bConst, bOff, cConst, cOff, xOff, fOff) gives the region polynomials
    b = bOff (bConst) or bOff + B,   c = cOff (cConst) or cOff + C,   X − Π = xOff + E,   2Z − Π = fOff + F,
    Π, X, Z, W as in `EL.ULowM` (R = 2Π − 2 − X = (X − Π) + (2Z − Π)).
  The point `yG` of an actual path has nonnegative coordinates when b, c match the spec (b = bOff, or b ≥ bOff),
  X − Π ≥ xOff and 2Z − Π ≥ fOff.  Pieces, constraints (`extras2`), sign convention and `certOK` are those of
  `EL.ULowM`/`EL.ULowM2`.
  * split (integer sizes): b, c ∈ {1, 2, ≥ 3} — nine specs; `C1U_split` for integer n.
  * base4: xOff = 21, fOff = 20 (`Xq_21`, `F_20`, cut t ≥ 5) — `C1U_base4` for m ≥ 4.
-/
import EnzymeLoadingLean.ULowM2
import EnzymeLoadingLean.ULowDom3

namespace EL.ULowG
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm EL.ULow
  EL.ULowDom EL.ULowM

structure Spec where
  bConst : Bool
  bOff : Nat
  cConst : Bool
  cOff : Nat
  xOff : Nat
  fOff : Nat

def gB (s : Spec) : Poly := if s.bConst then pc_ s.bOff else [(s.bOff, []), (1, [1])]
def gC (s : Spec) : Poly := if s.cConst then pc_ s.cOff else [(s.cOff, []), (1, [0, 1])]
def gXq (s : Spec) : Poly := [(s.xOff, []), (1, [0, 0, 1])]
def gF (s : Spec) : Poly := [(s.fOff, []), (1, [0, 0, 0, 1])]
def gP (s : Spec) : Poly := merge (merge (Poly.mul (pc_ 2) (gXq s)) (gF s)) (pc_ 2)
def gX (s : Spec) : Poly := merge (gP s) (gXq s)
def gZ (s : Spec) : Poly := merge (merge (gXq s) (gF s)) one
def gW (s : Spec) : Poly :=
  merge (merge (merge (Poly.mul (pc_ 2) (Poly.mul (gB s) (gP s))) (Poly.mul (Poly.mul (gB s) (gC s)) (gX s))) (pc_ (-1)))
    [(1, [0, 0, 0, 0, 1])]

def toG (s : Spec) (p : KPoly) : Poly :=
  p.foldr (fun t acc => merge (Poly.mul (pc_ t.1)
    (Poly.mul (powP (gB s) (dig t.2 0)) (Poly.mul (powP (gC s) (dig t.2 1)) (powP (gW s) (dig t.2 2))))) acc) []

noncomputable def yG (s : Spec) (b c P X W : ℝ) : Nat → ℝ := fun i =>
  if i = 0 then (if s.bConst then 0 else b - s.bOff) else if i = 1 then (if s.cConst then 0 else c - s.cOff) else
  if i = 2 then X - P - s.xOff else if i = 3 then 3 * P - 2 - 2 * X - s.fOff else
  if i = 4 then W + 1 - 2 * b * P - b * c * X else 0

/-- b, c match the spec -/
def Fits (s : Spec) (b c : ℝ) : Prop :=
  (if s.bConst then b = s.bOff else (s.bOff : ℝ) ≤ b) ∧ (if s.cConst then c = s.cOff else (s.cOff : ℝ) ≤ c)

theorem yG_vals (s : Spec) (b c P X W : ℝ) (hf : Fits s b c) :
    Poly.eval (yG s b c P X W) (gB s) = b ∧ Poly.eval (yG s b c P X W) (gC s) = c ∧
      Poly.eval (yG s b c P X W) (gP s) = P ∧ Poly.eval (yG s b c P X W) (gX s) = X ∧
      Poly.eval (yG s b c P X W) (gZ s) = 2 * P - 1 - X ∧ Poly.eval (yG s b c P X W) (gW s) = W := by
  obtain ⟨hb, hc⟩ := hf
  have eB : Poly.eval (yG s b c P X W) (gB s) = b := by
    unfold gB; cases h : s.bConst <;> simp only [h] at hb ⊢
    · simp [Poly.eval, monoEval, yG, h]
    · simp only [ite_true] at hb; simp [eval_pc, hb]
  have eC : Poly.eval (yG s b c P X W) (gC s) = c := by
    unfold gC; cases h : s.cConst <;> simp only [h] at hc ⊢
    · simp [Poly.eval, monoEval, yG, h]
    · simp only [ite_true] at hc; simp [eval_pc, hc]
  have eXq : Poly.eval (yG s b c P X W) (gXq s) = X - P := by simp [gXq, Poly.eval, monoEval, yG]
  have eF : Poly.eval (yG s b c P X W) (gF s) = 3 * P - 2 - 2 * X := by simp [gF, Poly.eval, monoEval, yG]
  have eP : Poly.eval (yG s b c P X W) (gP s) = P := by
    simp only [gP, Poly.eval_merge, Poly.eval_mul, eval_pc, eXq, eF]; push_cast; ring
  have eX : Poly.eval (yG s b c P X W) (gX s) = X := by simp only [gX, Poly.eval_merge, eP, eXq]; ring
  refine ⟨eB, eC, eP, eX, ?_, ?_⟩
  · simp only [gZ, Poly.eval_merge, eXq, eF, eval_one]; ring
  · simp only [gW, Poly.eval_merge, Poly.eval_mul, eval_pc, eP, eB, eC, eX]
    simp [Poly.eval, monoEval, yG]; ring

theorem toG_sound (s : Spec) (b c P X W : ℝ) (hf : Fits s b c) (p : KPoly) (hp : PG S3 14 p) :
    Poly.eval (yG s b c P X W) (toG s p) = kEval (tv b c W) p := by
  obtain ⟨eB, eC, -, -, -, eW⟩ := yG_vals s b c P X W hf
  induction p with
  | nil => simp [toG, Poly.eval, kEval_nil]
  | cons t p ih =>
    have hp' : PG S3 14 p := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    simp only [toG, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, ih hp', kEval_cons, keyEval_tv b c W 14 t.2 (hp t List.mem_cons_self)]
    simp only [Poly.eval_mul, eval_pc, eval_powP, eB, eC, eW]; ring

theorem yG_nonneg (s : Spec) (b c P X W : ℝ) (hf : Fits s b c) (hXq : (s.xOff : ℝ) ≤ X - P)
    (hF : (s.fOff : ℝ) ≤ 3 * P - 2 - 2 * X) (hW : 2 * b * P + b * c * X ≤ W + 1) : ∀ i, 0 ≤ yG s b c P X W i := by
  obtain ⟨hb, hc⟩ := hf
  intro i; unfold yG
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 <;> simp_all <;> linarith

/-! ### pieces and constraints on the spec region -/

def pbG (s : Spec) (d1 d2 : Poly) (par s1 s2 big : Bool) : Poly × List Poly :=
  let m1 := if s1 then d1 else neg d1
  let m2 := if s2 then d2 else neg d2
  let M := if big then m2 else m1
  let m := if big then m1 else m2
  (if s1 != s2 then
    (if (if par then !(if big then s2 else s1) else (if big then s2 else s1)) then
      merge (Poly.mul (gX s) M) (Poly.mul (gZ s) m)
     else merge (Poly.mul (sub (gX s) one) M) (Poly.mul (merge (gZ s) one) m))
   else merge (Poly.mul (sub M m) (if (if par then !s1 else s1) then gX s else sub (gX s) one))
     (Poly.mul m (sub (gP s) one)),
   [m1, m2, sub M m])

theorem pbG_eval (s : Spec) (y : Nat → ℝ) (d1 d2 : Poly) (par s1 s2 big : Bool) :
    Poly.eval y (pbG s d1 d2 par s1 s2 big).1 = pieceBnd (Poly.eval y d1) (Poly.eval y d2) (Poly.eval y (gX s))
      (Poly.eval y (gZ s)) (Poly.eval y (gP s)) par s1 s2 big ∧
    (pbG s d1 d2 par s1 s2 big).2.map (Poly.eval y) = pieceCons (Poly.eval y d1) (Poly.eval y d2) s1 s2 big := by
  cases par <;> cases s1 <;> cases s2 <;> cases big <;>
    simp [pbG, pieceBnd, pieceCons, Poly.eval_merge, Poly.eval_mul, eval_sub, eval_neg, eval_one] <;> ring

/-- the parity forms on the spec region (same order as `extras2`) -/
def exG (s : Spec) (par : Bool) : List Poly :=
  let B := gB s; let C := gC s; let X := gX s; let Z := gZ s; let P := gP s; let W := gW s
  (if par then [sub (merge W one) (merge (merge (Poly.mul C (Poly.mul (merge B one) X)) Z) C)]
   else [sub (merge W one) (merge (Poly.mul (Poly.mul (merge C one) (merge B one)) Z)
          (Poly.mul C (merge (Poly.mul (pc_ 2) (merge (Poly.mul (merge B one) (sub X P)) B)) one))),
        sub (merge W one) (merge (merge (Poly.mul (pc_ 2) (Poly.mul B P)) (Poly.mul (Poly.mul B C) X))
          (Poly.mul B C))]) ++
  [sub (Poly.mul (pc_ 2) (merge W one))
    (if par then merge (merge (Poly.mul (pc_ 2) (Poly.mul (Poly.mul (merge B one) (merge C one)) Z))
        (Poly.mul (merge B one) (sub (Poly.mul (pc_ 2) X) P))) (Poly.mul (pc_ 2) (Poly.mul B (merge C one)))
     else merge (merge (Poly.mul (Poly.mul (merge B one) (merge C one)) (sub (Poly.mul (pc_ 2) X) P))
        (Poly.mul (pc_ 2) (Poly.mul (merge B one) Z))) (Poly.mul (pc_ 2) (Poly.mul B (merge C one)))),
   sub (Poly.mul (pc_ 2) (merge W one))
    (merge (Poly.mul (Poly.mul (merge B one) (merge C (pc_ 2))) P) (Poly.mul (pc_ 2) (Poly.mul B (merge C one))))]

theorem exG_nonneg (s : Spec) (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hf : Fits s (n (m + 2)) (n (m + 3))) :
    ∀ g ∈ exG s (decide (Odd (m + 1))),
      0 ≤ Poly.eval (yG s (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W) g := by
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yG_vals s (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W hf
  have hsum := XZ_sum n (m + 1)
  have hZ : ZT n (m + 1) = 2 * PiT n (m + 1) - 1 - XT n (m + 1) := by linarith
  have h2 := bL2_cut n hn m W hW
  intro g hg
  rcases Nat.even_or_odd m with hm | hm
  · have hp : decide (Odd (m + 1)) = true := by simp [hm.add_one]
    rw [hp] at hg
    have h0 := bL_even n hn m W hW hm
    have h1 := b0_even n hn m W hW hm
    rw [hZ] at h0 h1
    simp only [exG, ite_true, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eB, eC, eX, eZ, eW]; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eZ, eP, eW]
      push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eP, eW]; push_cast; nlinarith
  · have hp : decide (Odd (m + 1)) = false := by simp [Nat.not_odd_iff_even.2 hm.add_one]
    rw [hp] at hg
    have h0 := bL_odd n hn m W hW hm
    have h0' := W_link_odd n hn m W hW hm
    have h1 := b0_odd n hn m W hW hm
    rw [hZ] at h0 h1
    simp only [exG, Bool.false_eq_true, ite_false, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with (rfl | rfl) | rfl | rfl
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eZ, eP, eW]; push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eP, eW]; push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eZ, eP, eW]
      push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eP, eW]; push_cast; nlinarith

def caseG (s : Spec) (sf s1 s2 : KPoly) (key : Bool × Bool × Bool × Bool) : Poly × List Poly :=
  let pb := pbG s (neg (toG s s1)) (neg (toG s s2)) key.1 key.2.1 key.2.2.1 key.2.2.2
  (sub (toG s sf) pb.1, pb.2 ++ exG s key.1)

def uGOK (s : Spec) (sf s1 s2 : KPoly) (cs : List (Nat × List (List Nat × Poly))) : Bool :=
  cs.length == 16 && (caseList.zip cs).all (fun q => certOK (caseG s sf s1 s2 q.1).1 (caseG s sf s1 s2 q.1).2 q.2.1 q.2.2)

def uclsG (s : Spec) (u : Nat) (cs : List (Nat × List (List Nat × Poly))) : Bool :=
  let q := gd TailData.uRepC u 0
  uGOK s ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 []) cs

theorem uGOK_case (s : Spec) (sf s1 s2 : KPoly) (cs : List (Nat × List (List Nat × Poly))) (h : uGOK s sf s1 s2 cs = true)
    (key : Bool × Bool × Bool × Bool) (hk : key ∈ caseList) :
    ∃ D cert, certOK (caseG s sf s1 s2 key).1 (caseG s sf s1 s2 key).2 D cert = true := by
  simp only [uGOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  have hi' : i < cs.length := by rw [hl]; simpa [caseList] using hi
  have hz : (caseList.zip cs)[i]'(by simp [hi, hi']) ∈ caseList.zip cs := List.getElem_mem _
  have := ha _ hz
  simp only [List.getElem_zip] at this
  exact ⟨_, _, this⟩

/-- a class certified on a spec satisfies (C1) at every actual path whose sizes and cut quantities fit the spec -/
theorem C1U_of_uG (s : Spec) (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (hu : u < 1716) (cs : List (Nat × List (List Nat × Poly))) (h : uclsG s u cs = true)
    (hf : Fits s (n (m + 2)) (n (m + 3))) (hxq : (s.xOff : ℝ) ≤ XT n (m + 1) - PiT n (m + 1))
    (hff : (s.fOff : ℝ) ≤ 2 * ZT n (m + 1) - PiT n (m + 1)) : C1U n W m u := by
  intro y hy
  have hq : gd TailData.uRepC u 0 < 2907 := by
    have := List.all_eq_true.1 urep_lt u (List.mem_range.2 hu); simpa using this
  have hg := (ct_rep _ hq).2
  set q := gd TailData.uRepC u 0
  set b := n (m + 2); set c := n (m + 3)
  set X := XT n (m + 1); set P := PiT n (m + 1)
  have hsum := XZ_sum n (m + 1)
  have hZe : ZT n (m + 1) = 2 * P - 1 - X := by linarith
  rw [hZe] at hff
  have hy0 := yG_nonneg s b c P X W hf hxq (by linarith) (W_link n hn m W hW)
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yG_vals s b c P X W hf
  set Y := yG s b c P X W
  set u1 := kEval (tv b c W) ((ct q).getD 1 []); set u2 := kEval (tv b c W) ((ct q).getD 2 [])
  set f := kEval (tv b c W) ((ct q).getD 0 [])
  have ef : Poly.eval Y (toG s ((ct q).getD 0 [])) = f := toG_sound s b c P X W hf _ (hg 0 (by norm_num))
  have e1 : Poly.eval Y (toG s ((ct q).getD 1 [])) = u1 := toG_sound s b c P X W hf _ (hg 1 (by norm_num))
  have e2 : Poly.eval Y (toG s ((ct q).getD 2 [])) = u2 := toG_sound s b c P X W hf _ (hg 2 (by norm_num))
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
  obtain ⟨D, cert, hcert⟩ := uGOK_case s _ _ _ cs h (par, s1, s2, big) (mem_caseList _ _ _ _)
  have hpe := pbG_eval s Y (neg (toG s ((ct q).getD 1 []))) (neg (toG s ((ct q).getD 2 []))) par s1 s2 big
  rw [eval_neg, eval_neg, e1, e2, eX, eZ, eP] at hpe
  have hgs : ∀ g ∈ (caseG s ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 []) (par, s1, s2, big)).2,
      0 ≤ Poly.eval Y g := by
    intro g hgm
    simp only [caseG, List.mem_append] at hgm
    rcases hgm with hgm | hgm
    · have hm' : Poly.eval Y g ∈ (pbG s (neg (toG s ((ct q).getD 1 []))) (neg (toG s ((ct q).getD 2 []))) par s1 s2
          big).2.map (Poly.eval Y) := List.mem_map.2 ⟨g, hgm, rfl⟩
      rw [hpe.2] at hm'
      exact hc _ hm'
    · exact exG_nonneg s n hn m W hW hf g hgm
  have hp := certOK_sound Y hy0 _ _ hgs D cert hcert
  simp only [caseG, eval_sub, ef, hpe.1] at hp
  have hpb := piece_bound n hn (m + 1) d1 d2 s1 s2 big hc
  rw [hZe] at hpb
  have hle := le_h (Ht n (m + 1)) (Ht_ne n _) (d1, d2) y (by rw [← Horig_eq n W]; exact hy)
  unfold hT at hpb
  unfold ip at hle; simp only at hle
  simp only [d1, d2] at hle
  linarith

end EL.ULowG
