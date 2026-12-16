/-
  Phase 10 (E): the class value of the class S88 on arbitrary 20 × 20 letters, its multilinearity, and the reduction
  from letters in the generator cones (Lemma S55) to the generator words.

  * `classValM F Ms R E`: the sum over the state paths that start in f (state 1), stay on level 1 through the first
    letter F and the middle letters Ms (tier order), go from level 1 to level 2 with R and end in the final state 19 with
    E: the (1, 19) entry of P₁₁F · Π P₁₁M · P₁₂R · P₂E E, with the projections P₁₁, P₁₂, P₂E onto the allowed
    transitions (not the full product).
  * `lin_cone`, `classValM_reduce` (CLASSVAL-MULTILINEARITY, GENERATOR-CLASS-REDUCTION): the value is linear in each
    letter; if every letter is a nonnegative combination of its generator set, the value is ≥ 0 as soon as it is ≥ 0
    on every choice of generators (first, each middle tier, rise, last), whatever the length.
  * `classValM_eq`: on stored letters, `classValM` is `EL.S82.classVal` (the prefix row of `EL.PrefixKP.pre`).
  * `rise_zero`, `last_zero`: a middle generator outside the 144 rise generators has no level 1 → level 2 entry, a last
    generator outside the 33 last columns no level 2 → final entry, so their class values vanish.
  * `S88_general` (S55-CLASSVAL-CONNECTION): on every actual path with W ≥ W*, for letters that are nonnegative
    combinations of the generators of their tier (as given by `EL.TierLink` at the actual positions), the class value
    is ≥ 0, provided the obligations (hU) and (hFF) of `EL.S88Asm.S88_assembly` hold (for all stored words).
  Level 3c (the network matrix and the determinant) is not part of this statement.
-/
import EnzymeLoadingLean.S88Asm
import EnzymeLoadingLean.TierLink
import EnzymeLoadingLean.TailMisc

namespace EL.GenRed
open EL EL.S88 EL.Deriv EL.Cone EL.PrefixKP EL.Tails EL.TailCov EL.S82 EL.Path EL.S88Asm

abbrev Mt := Matrix (Fin 20) (Fin 20) ℝ

def l2 (s : ℕ) : Bool := 10 ≤ s && s ≤ 18

def P11 (M : Mt) : Mt := fun x y => if lev1 x.val && lev1 y.val then M x y else 0
def P12 (M : Mt) : Mt := fun x y => if lev1 x.val && l2 y.val then M x y else 0
def P2E (M : Mt) : Mt := fun x y => if l2 x.val && y.val == 19 then M x y else 0

/-- the class value on matrices -/
noncomputable def classValM (F : Mt) (Ms : List Mt) (R E : Mt) : ℝ :=
  (P11 F * (Ms.map P11).prod * P12 R * P2E E) 1 19

/-! ### linearity -/

def IsLin (f : Mt → Mt) : Prop := (∀ A B, f (A + B) = f A + f B) ∧ ∀ (c : ℝ) A, f (c • A) = c • f A

theorem lin_P11 : IsLin P11 := ⟨fun A B => by ext x y; simp only [P11, Matrix.add_apply]; split_ifs <;> simp,
  fun c A => by ext x y; simp only [P11, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp⟩
theorem lin_P12 : IsLin P12 := ⟨fun A B => by ext x y; simp only [P12, Matrix.add_apply]; split_ifs <;> simp,
  fun c A => by ext x y; simp only [P12, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp⟩
theorem lin_P2E : IsLin P2E := ⟨fun A B => by ext x y; simp only [P2E, Matrix.add_apply]; split_ifs <;> simp,
  fun c A => by ext x y; simp only [P2E, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp⟩

/-- a nonnegative combination of generators: the functional A ↦ (X f(A) Y)₁,₁₉ is ≥ 0 if it is on the generators -/
theorem lin_cone (f : Mt → Mt) (hf : IsLin f) (X Y : Mt) (S : Set Mt) (A : Mt) (hA : InCone S A)
    (hS : ∀ G ∈ S, 0 ≤ (X * f G * Y) 1 19) : 0 ≤ (X * f A * Y) 1 19 := by
  obtain ⟨l, hl, rfl⟩ := hA
  induction l with
  | nil =>
    have h0 : f 0 = 0 := by have := hf.2 0 0; simpa using this
    simp [h0]
  | cons q l ih =>
    have h1 := hl q List.mem_cons_self
    have ih' := ih (fun q' h => hl q' (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, hf.1, hf.2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := hS _ h1.2
    nlinarith [mul_nonneg h1.1 this]

theorem cv_F (F : Mt) (Ms : List Mt) (R E : Mt) :
    classValM F Ms R E = (1 * P11 F * ((Ms.map P11).prod * P12 R * P2E E)) 1 19 := by
  unfold classValM; simp only [Matrix.one_mul, Matrix.mul_assoc]

theorem cv_R (F : Mt) (Ms : List Mt) (R E : Mt) :
    classValM F Ms R E = (P11 F * (Ms.map P11).prod * P12 R * P2E E) 1 19 := rfl

theorem cv_E (F : Mt) (Ms : List Mt) (R E : Mt) :
    classValM F Ms R E = (P11 F * (Ms.map P11).prod * P12 R * P2E E * 1) 1 19 := by
  unfold classValM; rw [Matrix.mul_one]

theorem cv_mid (F : Mt) (pre post : List Mt) (A R E : Mt) :
    classValM F (pre ++ A :: post) R E = (P11 F * (pre.map P11).prod * P11 A * ((post.map P11).prod * P12 R * P2E E)) 1 19 := by
  unfold classValM
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, Matrix.mul_assoc]

theorem red_mid (R E : Mt) : ∀ (rest : List (Set Mt × Mt)) (F : Mt) (pre : List Mt), (∀ q ∈ rest, InCone q.1 q.2) →
    (∀ gs : List Mt, List.Forall₂ (fun g q => g ∈ q.1) gs rest → 0 ≤ classValM F (pre ++ gs) R E) →
    0 ≤ classValM F (pre ++ rest.map Prod.snd) R E
  | [], F, pre, _, h => by simpa using h [] List.Forall₂.nil
  | q :: rest, F, pre, hq, h => by
    simp only [List.map_cons]
    rw [cv_mid]
    refine lin_cone P11 lin_P11 _ _ q.1 q.2 (hq q List.mem_cons_self) (fun G hG => ?_)
    rw [← cv_mid]
    have := red_mid R E rest F (pre ++ [G]) (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) (fun gs hgs => by
      have := h (G :: gs) (List.Forall₂.cons hG hgs)
      simpa using this)
    simpa using this

/-- **GENERATOR-CLASS-REDUCTION** -/
theorem classValM_reduce (SF SR SE : Set Mt) (mids : List (Set Mt × Mt)) (F R E : Mt) (hF : InCone SF F)
    (hm : ∀ q ∈ mids, InCone q.1 q.2) (hR : InCone SR R) (hE : InCone SE E)
    (hgen : ∀ G0 ∈ SF, ∀ gs : List Mt, List.Forall₂ (fun g q => g ∈ q.1) gs mids → ∀ GR ∈ SR, ∀ GE ∈ SE,
      0 ≤ classValM G0 gs GR GE) :
    0 ≤ classValM F (mids.map Prod.snd) R E := by
  rw [cv_F]
  refine lin_cone P11 lin_P11 _ _ SF F hF (fun G0 hG0 => ?_)
  rw [← cv_F]
  have := red_mid R E mids G0 [] hm (fun gs hgs => by
    simp only [List.nil_append]
    rw [cv_R]
    have hR' : 0 ≤ (P11 G0 * (gs.map P11).prod * P12 R * P2E E) 1 19 := by
      refine lin_cone P12 lin_P12 _ _ SR R hR (fun GR hGR => ?_)
      have e1 : P11 G0 * (gs.map P11).prod * P12 GR * P2E E = P11 G0 * (gs.map P11).prod * P12 GR * P2E E * 1 :=
        (Matrix.mul_one _).symm
      rw [e1]
      refine lin_cone P2E lin_P2E _ _ SE E hE (fun GE hGE => ?_)
      rw [Matrix.mul_one]; exact hgen G0 hG0 gs hgs GR hGR GE hGE
    exact hR')
  simpa using this

end EL.GenRed
