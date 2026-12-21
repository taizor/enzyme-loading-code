/-
  Phase 26: the cone reduction of the S88 U parts by the Kronecker test.

  For an entry (u, t) of the triangle t with base classes v₁, v₂, v₃, the numerators N_k = u · X_k (X₁ = v₂ × v₃,
  X₂ = v₃ × v₁, X₃ = v₁ × v₂) and the determinant D = v₁ · X₁ have the sign of the triangle on domain A.  Phase 18
  stored the 162 cross products and expanded every product in the kernel (UConeChecks, about 34 minutes).  Here each
  N_k and D is an expression of the U parts (b = 1 + a₀, c = 1 + a₁, W = 8b + 5bc − 1 + a₂), evaluated at the
  Kronecker point; the cross products are not stored.
-/
import EnzymeLoadingLean.UCone
import EnzymeLoadingLean.KronTree

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.Kron EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm

def onePlusU (i : Nat) : Poly := [(1, []), (1, varMono i)]

/-- a packed polynomial in b, c, W as a list of monomials -/
def kToPoly (p : KPoly) : Poly := p.map (fun t => (t.1, [dig t.2 0, dig t.2 1, dig t.2 2]))

/-- W = 8b + 5bc − 1 + a₂ with b = 1 + a₀, c = 1 + a₁ -/
def kWP : Poly := [(12, []), (13, [1]), (5, [0, 1]), (5, [1, 1]), (1, [0, 0, 1])]
def imgU : Nat → List Poly := fun _ => [onePlusU 0, onePlusU 1, kWP]

def fU (u i : Nat) : KE := .fac 0 (kToPoly (uK u i))
def negK (e : KE) : KE := .mul (.fac 0 [(-1, [])]) e
def crossK (p q i : Nat) : KE :=
  if i = 0 then .add (.mul (fU p 1) (fU q 2)) (negK (.mul (fU p 2) (fU q 1)))
  else if i = 1 then .add (.mul (fU p 2) (fU q 0)) (negK (.mul (fU p 0) (fU q 2)))
  else .add (.mul (fU p 0) (fU q 1)) (negK (.mul (fU p 1) (fU q 0)))
def xK (v1 v2 v3 k i : Nat) : KE :=
  if k = 0 then crossK v2 v3 i else if k = 1 then crossK v3 v1 i else crossK v1 v2 i
def numK (u v1 v2 v3 k : Nat) : KE :=
  .add (.add (.mul (fU u 0) (xK v1 v2 v3 k 0)) (.mul (fU u 1) (xK v1 v2 v3 k 1))) (.mul (fU u 2) (xK v1 v2 v3 k 2))
def sgnK (fl : Bool) (e : KE) : KE := if fl then e else negK e

/-- the box: exponents < 8, coefficient sums < 2^35 -/
def SU : Nat := 8
def wU : Nat := 36

def ptU : Nat → Nat → Int := fun t j => evalZ (Xk SU wU) ((imgU t).getD j Kron.one)

def bndOK (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV imgU e v < SU)) && decide (nA imgU e < 2 ^ (wU - 1))

/-- a triangle: base classes, and v₁ · X₁ has the sign of the triangle (strictly) -/
def triK (t : Nat) : Bool :=
  decide (t < UConeData.nTri) && UConeData.baseIds.contains (tri t).1 && UConeData.baseIds.contains (tri t).2.1 &&
    UConeData.baseIds.contains (tri t).2.2.1 &&
  (let e := sgnK (tri t).2.2.2 (numK (tri t).1 (tri t).1 (tri t).2.1 (tri t).2.2.1 0)
   bndOK e && kronPos SU wU (evZ ptU e))

/-- an entry (u, t): the three numerators u · X_k have the sign of the triangle -/
def entK (e : Nat × Nat) : Bool :=
  decide (e.1 < 1716) && decide (e.2 < UConeData.nTri) &&
  (List.range 3).all (fun k =>
    let x := sgnK (tri e.2).2.2.2 (numK e.1 (tri e.2).1 (tri e.2).2.1 (tri e.2).2.2.1 k)
    bndOK x && kronOK SU wU (evZ ptU x))

set_option Elab.async false in
set_option maxRecDepth 100000 in
theorem triK_all : (List.range UConeData.nTri).all triK = true := by decide +kernel

set_option Elab.async false in
set_option maxRecDepth 100000 in
theorem entK_all : UConeData.allEntries.all entK = true := by decide +kernel

/-! ## soundness -/

theorem keyEval_tv (b c W : ℝ) (k : Nat) : keyEval (tv b c W) k = b ^ dig k 0 * c ^ dig k 1 * W ^ dig k 2 := by
  simp [keyEval, NV, Finset.prod_range_succ, tv]

theorem kToPoly_eval (b c W : ℝ) (p : KPoly) :
    Poly.eval (fun j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1) (kToPoly p) =
      kEval (tv b c W) p := by
  induction p with
  | nil => simp [kToPoly, Poly.eval, kEval]
  | cons t p ih =>
    simp only [kToPoly, List.map_cons] at ih ⊢
    rw [kEval_cons, Poly.eval, ih, keyEval_tv]
    simp [monoEval, mul_assoc]

theorem imgU_eval (b c W : ℝ) (t : Nat) :
    (fun j => Poly.eval (zA b c W) ((imgU t).getD j Kron.one)) =
      (fun j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1) := by
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · simp [imgU, onePlusU, Poly.eval, monoEval, varMono, zA, tv]
  · simp [imgU, onePlusU, Poly.eval, monoEval, varMono, zA, tv]
  · simp [imgU, kWP, Poly.eval, monoEval, zA, tv]; ring
  · rw [List.getD_eq_default _ _ (by simp [imgU]; omega)]
    simp [Kron.one, Poly.eval, monoEval, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]

theorem imgU_len : ∀ t j, lenOK ((imgU t).getD j Kron.one) = true := by
  intro t j
  show lenOK ([onePlusU 0, onePlusU 1, kWP].getD j Kron.one) = true
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · decide
  · decide
  · decide
  · rw [List.getD_eq_default _ _ (by simp; omega)]; decide

/-- **one entry, by the Kronecker test**: (C1) for the three base classes of the triangle gives (C1) for the
class of the entry -/
theorem C1U_of_entryK (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (e : Nat × Nat) (he : entK e = true) (ht : triK e.2 = true)
    (h1 : C1U n W m (tri e.2).1) (h2 : C1U n W m (tri e.2).2.1) (h3 : C1U n W m (tri e.2).2.2.1) :
    C1U n W m e.1 := by
  obtain ⟨u, t⟩ := e
  rcases htri : tri t with ⟨v1, v2, v3, fl⟩
  simp only at h1 h2 h3 ht he ⊢
  rw [htri] at h1 h2 h3
  simp only [entK, triK, htri, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at he ht
  obtain ⟨-, hN⟩ := he
  obtain ⟨-, hDb, hD⟩ := ht
  set b := n (m + 2); set c := n (m + 3)
  set z := zA b c W
  have hz : ∀ v, 0 ≤ z v := by
    intro v; have := dom_A n hn m W hW; simp only [z, zA, tv]
    have := hn (m + 2); have := hn (m + 3); split_ifs <;> nlinarith
  have hy : (fun t j => Poly.eval z ((imgU t).getD j Kron.one)) =
      (fun _ j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1) := by
    funext t; exact imgU_eval b c W t
  have val : ∀ x : KE, bndOK x = true → kronOK SU wU (evZ ptU x) = true →
      0 ≤ evR (fun _ j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1) x := by
    intro x hb hk
    simp only [bndOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
    rw [← hy]
    exact tree_cnV imgU imgU_len SU wU (by norm_num [wU]) x (by norm_num [SU]) hb.1 hb.2 hk z hz
  have valD : 0 < evR (fun _ j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1)
      (sgnK fl (numK v1 v1 v2 v3 0)) := by
    simp only [bndOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hDb
    rw [← hy]
    exact tree_posV imgU imgU_len SU wU (by norm_num [wU]) _ (by norm_num [SU]) hDb.1 hDb.2 hD z hz
  have eN0 := val _ (hN 0 (by norm_num)).1 (hN 0 (by norm_num)).2
  have eN1 := val _ (hN 1 (by norm_num)).1 (hN 1 (by norm_num)).2
  have eN2 := val _ (hN 2 (by norm_num)).1 (hN 2 (by norm_num)).2
  have hm1 : Poly.eval (fun j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1)
      [((-1 : Int), ([] : Mono))] = -1 := by simp [Poly.eval, monoEval]
  intro y hy'
  have H1 := h1 y hy'
  have H2 := h2 y hy'
  have H3 := h3 y hy'
  refine finish _ _ _ _ _ _ _ _ (cramer _ _ _ _ _ _ _ _ _ _ _ _ y.1 y.2) H1 H2 H3 ?_
  cases fl
  · simp only [sgnK, numK, xK, crossK, fU, negK, evR, kToPoly_eval, hm1, uK, Bool.false_eq_true, ↓reduceIte,
      show (1 : Nat) ≠ 0 from by norm_num, show (2 : Nat) ≠ 0 from by norm_num, show (2 : Nat) ≠ 1 from by norm_num]
      at valD eN0 eN1 eN2
    right; unfold rdet; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [sgnK, numK, xK, crossK, fU, negK, evR, kToPoly_eval, hm1, uK, ↓reduceIte,
      show (1 : Nat) ≠ 0 from by norm_num, show (2 : Nat) ≠ 0 from by norm_num, show (2 : Nat) ≠ 1 from by norm_num]
      at valD eN0 eN1 eN2
    left; unfold rdet; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end EL.UCone
