/-
  Phase 05 (B1): the 296 letter-ray inequalities of Lemma S64 (37 letters × 8 rays), checked by the kernel on the
  integer data (every entry is affine in n), and their soundness for every real n ≥ 1 and, by the reduction to the
  8 rays (EL.Cones.ray_reduce), for every direction u.
    g > 0 (kind pos):  0 ≤ g ≤ n  and  ⟨v, u⟩ ≤ c1t n u = max_j (n + [u_j > 0]) u_j
    g ≤ 0 (kind neg):  -(n+1) ≤ g ≤ 0  and  ⟨v, u⟩ ≤ (n + 1 + g) M(u) - n m(u)
  For the base t = 0 → 1 every letter of kind neg is a carrier (g = -(n+1)) or has |g| ≤ n.
-/
import EnzymeLoadingLean.LetterData
import EnzymeLoadingLean.Cones

namespace EL.Letters
open EL.Support EL.Cones

/-- c₀ + c₁ n ≥ 0 for every n ≥ 1 (sufficient test: c₁ ≥ 0 and c₀ + c₁ ≥ 0) -/
def nn1 (c0 c1 : Int) : Bool := decide (0 ≤ c1) && decide (0 ≤ c0 + c1)

/-- ray test, kind pos: ⟨v, r⟩ ≤ n r_j + max(r_j, 0) for j = 1 or j = 2 -/
def posRay (l : LData) (r : Int × Int) : Bool :=
  nn1 (max r.1 0 - (l.ac * r.1 + l.bc * r.2)) (r.1 - (l.an * r.1 + l.bn * r.2)) ||
  nn1 (max r.2 0 - (l.ac * r.1 + l.bc * r.2)) (r.2 - (l.an * r.1 + l.bn * r.2))

/-- ray test, kind neg: ⟨v, r⟩ ≤ (n + 1 + g) M(r) - n m(r) -/
def negRay (l : LData) (r : Int × Int) : Bool :=
  nn1 ((1 + l.gc) * max |r.1| |r.2| - (l.ac * r.1 + l.bc * r.2))
      ((1 + l.gn) * max |r.1| |r.2| - min r.1 r.2 - (l.an * r.1 + l.bn * r.2))

def posOK (l : LData) : Bool :=
  nn1 l.gc l.gn && nn1 (-l.gc) (1 - l.gn) && (List.finRange 8).all (fun i => posRay l (rayZ i))

def negOK (l : LData) : Bool :=
  nn1 (-l.gc) (-l.gn) && nn1 (1 + l.gc) (1 + l.gn) && (List.finRange 8).all (fun i => negRay l (rayZ i))

def carrier (l : LData) : Bool := l.gc == -1 && l.gn == -1

/-- the step test and the base test of one letter -/
def letterOK (l : LData) : Bool := posOK l || (negOK l && (carrier l || nn1 l.gc (1 + l.gn)))

/-- **the 296 letter-ray inequalities** (37 letters × 8 rays) and the base condition, by the kernel -/
theorem letters_ok : letterData.all letterOK = true := by decide

theorem length_letterData : letterData.length = 37 := rfl

/-- the letter i (0 ≤ i < 37) -/
def L (i : Fin 37) : LData := letterData.get (i.cast length_letterData.symm)

theorem L_ok (i : Fin 37) : letterOK (L i) = true :=
  List.all_eq_true.1 letters_ok _ (List.get_mem _ _)

/-! ### real semantics -/

def gR (l : LData) (n : ℝ) : ℝ := l.gc + l.gn * n
def vR (l : LData) (n : ℝ) : Row := (l.ac + l.an * n, l.bc + l.bn * n)

theorem nn1_sound {c0 c1 : Int} (h : nn1 c0 c1 = true) {n : ℝ} (hn : 1 ≤ n) : 0 ≤ (c0 : ℝ) + c1 * n := by
  simp only [nn1, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) ≤ c1 := by exact_mod_cast h.1
  have h2 : (0 : ℝ) ≤ c0 + c1 := by exact_mod_cast h.2
  nlinarith

theorem rayR (i : Fin 8) : ray i = (((rayZ i).1 : ℝ), ((rayZ i).2 : ℝ)) := rfl

theorem posRay_sound (l : LData) (r : Int × Int) (h : posRay l r = true) (n : ℝ) (hn : 1 ≤ n) :
    ip (vR l n) ((r.1 : ℝ), (r.2 : ℝ)) ≤ c1t n ((r.1 : ℝ), (r.2 : ℝ)) := by
  simp only [posRay, Bool.or_eq_true] at h
  unfold ip vR c1t
  simp only
  rcases h with h | h
  · have := nn1_sound h hn; push_cast at this
    have hm : max ((r.1 : ℝ)) 0 = ((max r.1 0 : Int) : ℝ) := by push_cast; rfl
    refine le_trans ?_ (le_max_left _ _)
    rw [hm]; push_cast at hm ⊢; nlinarith [this]
  · have := nn1_sound h hn; push_cast at this
    refine le_trans ?_ (le_max_right _ _)
    nlinarith [this]

theorem negRay_sound (l : LData) (r : Int × Int) (h : negRay l r = true) (n : ℝ) (hn : 1 ≤ n) :
    ip (vR l n) ((r.1 : ℝ), (r.2 : ℝ)) ≤ (n + 1 + gR l n) * Mx ((r.1 : ℝ), (r.2 : ℝ)) - n * mn ((r.1 : ℝ), (r.2 : ℝ)) := by
  have := nn1_sound h hn
  push_cast at this
  unfold ip vR Mx mn gR
  simp only
  nlinarith [this]

/-- kind pos, for every direction -/
theorem posOK_sound (l : LData) (h : posOK l = true) (n : ℝ) (hn : 1 ≤ n) :
    0 ≤ gR l n ∧ gR l n ≤ n ∧ ∀ u, ip (vR l n) u ≤ c1t n u := by
  simp only [posOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 := nn1_sound h1 hn; have e2 := nn1_sound h2 hn
  push_cast at e1 e2
  refine ⟨by unfold gR; linarith, by unfold gR; linarith, fun u => ?_⟩
  refine ray_reduce _ _ (ip_coneLin _) (c1t_coneLin n hn) (fun i => ?_) u
  have hi := List.all_eq_true.1 h3 i (List.mem_finRange i)
  rw [rayR]; exact posRay_sound l _ hi n hn

/-- kind neg, for every direction -/
theorem negOK_sound (l : LData) (h : negOK l = true) (n : ℝ) (hn : 1 ≤ n) :
    gR l n ≤ 0 ∧ 0 ≤ n + 1 + gR l n ∧ ∀ u, ip (vR l n) u ≤ (n + 1 + gR l n) * Mx u - n * mn u := by
  simp only [negOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 := nn1_sound h1 hn; have e2 := nn1_sound h2 hn
  push_cast at e1 e2
  refine ⟨by unfold gR; linarith, by unfold gR; linarith, fun u => ?_⟩
  refine ray_reduce _ (fun u => (n + 1 + gR l n) * Mx u - n * mn u) (ip_coneLin _)
    ((Mx_coneLin.smul _).sub (mn_coneLin.smul _)) (fun i => ?_) u
  have hi := List.all_eq_true.1 h3 i (List.mem_finRange i)
  rw [rayR]; exact negRay_sound l _ hi n hn

end EL.Letters
