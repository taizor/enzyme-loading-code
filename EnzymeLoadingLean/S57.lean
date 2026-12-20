/-
  Phase 16: **Lemma S57** (the open end).  Every middle letter's column into the final state (19) is a nonnegative
  combination of last letters' columns into the final state, with coefficients num_j / den, den > 0 and num_j ≥ 0 on
  n ≥ 1, W ≥ 2n - 1.  727 certificates (S57Data, from converter/s57_prefix_end.py) are checked by `EL.Cone.certOK` on
  the column restrictions; the middle letter 528 has no entry into the final state.
-/
import EnzymeLoadingLean.S57Data
import EnzymeLoadingLean.ConeCert

namespace EL.S57
open EL EL.S88 EL.Deriv EL.Cone

abbrev C := Nat × List Nat × List Nat × List (List Nat)

/-- the entries of a letter into the final state -/
def colR (L : Ent) : Ent := L.filter (fun e => e.2.1 == 19)

theorem entryP_colR (L : Ent) (x : Nat) : entryP (colR L) x 19 = entryP L x 19 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold colR at ih ⊢
    rw [List.filter_cons]
    by_cases h : e.2.1 = 19
    · simp only [h, beq_self_eq_true, ↓reduceIte, entryP, List.foldr_cons]
      unfold entryP at ih; rw [ih]
    · simp only [show (e.2.1 == 19) = false from by simpa using h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; unfold entryP; simp only [List.foldr_cons]
      rw [ite_cond_eq_false _ _ (by simp [h])]

theorem ev_colR (L : Ent) (n W : ℝ) (x : Nat) : ev (colR L) n W x 19 = ev L n W x 19 := by
  unfold ev; rw [entryP_colR]

/-- one certificate: a middle letter, den, the support (last letters), nums -/
def cOK (c : C) : Bool :=
  decide (c.1 < 728) && c.2.2.1.all (fun j => decide (j < 271)) &&
    certOK (colR (letterOf 1 c.1)) (c.2.2.1.map (fun j => colR (letterOf 2 j))) (decodeP c.2.1) (c.2.2.2.map decodeP)

theorem ok0 : S57Data.certs0.all cOK = true := by decide +kernel
theorem ok1 : S57Data.certs1.all cOK = true := by decide +kernel
theorem ok2 : S57Data.certs2.all cOK = true := by decide +kernel
theorem ok3 : S57Data.certs3.all cOK = true := by decide +kernel
theorem ok4 : S57Data.certs4.all cOK = true := by decide +kernel
theorem ok5 : S57Data.certs5.all cOK = true := by decide +kernel
theorem ok6 : S57Data.certs6.all cOK = true := by decide +kernel
theorem ok7 : S57Data.certs7.all cOK = true := by decide +kernel

def allCerts : List C := S57Data.certs0 ++ S57Data.certs1 ++ S57Data.certs2 ++ S57Data.certs3 ++ S57Data.certs4 ++
  S57Data.certs5 ++ S57Data.certs6 ++ S57Data.certs7

theorem all_ok : allCerts.all cOK = true := by
  simp only [allCerts, List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, Bool.and_self]

/-- every middle letter except 528 has a certificate -/
theorem cover : allCerts.map (·.1) = (List.range 728).erase 528 := by decide +kernel

/-- the middle letter 528 has no entry into the final state -/
theorem empty528 : (letterOf 1 528).all (fun e => e.2.1 != 19) = true := by decide +kernel

theorem zip_sum (a : Poly → ℝ) (b : Ent → ℝ) (f : ℕ → Ent) : ∀ (nums : List Poly) (sup : List ℕ),
    (List.zipWith (fun p G => a p * b G) nums (sup.map f)).sum =
      ((List.zipWith (fun p j => (a p, j)) nums sup).map (fun q => q.1 * b (f q.2))).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | p :: ps, j :: js => by simp [zip_sum a b f ps js]

theorem zip_mem (a : Poly → ℝ) (P : ℝ → Prop) (Q : ℕ → Prop) : ∀ (nums : List Poly) (sup : List ℕ),
    (∀ p ∈ nums, P (a p)) → (∀ j ∈ sup, Q j) → ∀ q ∈ List.zipWith (fun p j => (a p, j)) nums sup, P q.1 ∧ Q q.2
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | p :: ps, j :: js, h, h' => by
    intro q hq
    simp only [List.zipWith_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨h p List.mem_cons_self, h' j List.mem_cons_self⟩
    · exact zip_mem a P Q ps js (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
        (fun j' hj' => h' j' (List.mem_cons_of_mem _ hj')) q hq

/-- **Lemma S57**: the column of the middle letter g into the final state is a nonnegative combination of columns of
last letters into the final state. -/
theorem S57_col (g : ℕ) (hg : g < 728) (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) :
    ∃ l : List (ℝ × ℕ), (∀ q ∈ l, 0 ≤ q.1 ∧ q.2 < 271) ∧
      ∀ x, ev (letterOf 1 g) n W x 19 = (l.map (fun q => q.1 * ev (letterOf 2 q.2) n W x 19)).sum := by
  by_cases h528 : g = 528
  · subst h528
    refine ⟨[], by simp, fun x => ?_⟩
    simp only [List.map_nil, List.sum_nil]
    refine ev_zero_of _ n W x 19 (fun e he _ h19 => ?_)
    have := List.all_eq_true.1 empty528 e he
    simp [h19] at this
  · have hmem : g ∈ allCerts.map (·.1) := by
      rw [cover]; exact (List.mem_erase_of_ne h528).2 (List.mem_range.2 hg)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
    have hok := List.all_eq_true.1 all_ok c hc
    simp only [cOK, Bool.and_eq_true] at hok
    obtain ⟨⟨_, hsup⟩, hcert⟩ := hok
    have hs := signOK_sound _ _ (by simp only [certOK, Bool.and_eq_true] at hcert; exact hcert.1.2) n W hn hW
    refine ⟨List.zipWith (fun p j => (Poly.eval (xs n W) p / Poly.eval (xs n W) (decodeP c.2.1), j))
      (c.2.2.2.map decodeP) c.2.2.1, zip_mem _ (fun r => 0 ≤ r) (fun j => j < 271) _ _ hs.2
        (fun j hj => by simpa using List.all_eq_true.1 hsup j hj), fun x => ?_⟩
    have he := cert_entry _ _ _ _ hcert n W hn hW x 19
    rw [ev_colR] at he
    rw [he, zip_sum (fun p => Poly.eval (xs n W) p / Poly.eval (xs n W) (decodeP c.2.1))
      (fun G => ev G n W x 19) (fun j => colR (letterOf 2 j))]
    simp only [ev_colR]

end EL.S57
