/-
  Phase 06 (C): GENERATOR-COVERAGE-1078-392.  Every stored vertex letter (79 first / 728 middle / 271 last) is a generator
  (33 / 282 / 77) or has a checked certificate (46 / 446 / 194, all 686 checked by the kernel in First, Last, Mid0..Mid7);
  hence on the domain n ≥ 1, W ≥ 2n - 1 every letter is a nonnegative combination of the generators of its tier type, and
  every word (first letter, middle letters, last letter; tier-dependent sizes, each tier in the domain) is a nonnegative
  combination of generator words; an entry nonnegative on all generator words is nonnegative on all words.
  The position hull lemma (hull vertices of the original position region) is NOT formalized: Lemma S55 is not complete.
-/
import EnzymeLoadingLean.Cones686.Mid7

namespace EL.Cone
open EL EL.ConeData EL.Deriv

theorem all_of_chunks {α : Type*} (p : α → Bool) (l : List α) (c : Nat) :
    ∀ k, (∀ j < k, ((l.drop (c * j)).take c).all p = true) → (l.take (c * k)).all p = true
  | 0, _ => by simp
  | k + 1, h => by
    rw [show c * (k + 1) = c * k + c by ring, List.take_add, List.all_append, Bool.and_eq_true]
    exact ⟨all_of_chunks p l c k (fun j hj => h j (by omega)), h k (by omega)⟩

/-- all 686 certificates hold -/
theorem certs_ok : firstCerts.all pilotOK = true ∧ midCerts.all pilotOK = true ∧ lastCerts.all pilotOK = true := by
  refine ⟨first_all, ?_, last_all⟩
  have hlen : midCerts.length ≤ 56 * 8 := by decide +kernel
  have := all_of_chunks pilotOK midCerts 56 8 (fun j hj => by
    interval_cases j
    exacts [mid_0, mid_1, mid_2, mid_3, mid_4, mid_5, mid_6, mid_7])
  rwa [List.take_of_length_le hlen] at this

def certsOf (typ : Nat) : List CertData := match typ with | 0 => firstCerts | 1 => midCerts | _ => lastCerts
def countOf (typ : Nat) : Nat := match typ with | 0 => 79 | 1 => 728 | _ => 271

/-- **coverage**: the letter counts, and every letter index is exactly one of: a generator, a certified letter -/
theorem coverage : ∀ typ < 3, (match typ with | 0 => TierDB.firstL | 1 => TierDB.midL | _ => TierDB.lastL).length = countOf typ ∧
    (List.range (countOf typ)).all (fun i => (gensOf typ).contains i != (certsOf typ).any (fun c => c.letter == i)) = true ∧
    (certsOf typ).all (fun c => c.typ == typ) = true := by
  decide +kernel

theorem counts : firstCerts.length = 46 ∧ midCerts.length = 446 ∧ lastCerts.length = 194 := by decide +kernel

/-- **every stored letter is in the cone of the generators of its tier type** on n ≥ 1, W ≥ 2n - 1 -/
theorem letter_inCone (typ : Nat) (htyp : typ < 3) (i : Nat) (hi : i < countOf typ) (n W : ℝ) (hn : 1 ≤ n)
    (hW : 2 * n - 1 ≤ W) :
    InCone {G | ∃ g ∈ gensOf typ, G = mat (letterOf typ g) n W} (mat (letterOf typ i) n W) := by
  obtain ⟨-, hcov, htype⟩ := coverage typ htyp
  have hx := List.all_eq_true.1 hcov i (List.mem_range.2 hi)
  by_cases hg : (gensOf typ).contains i = true
  · exact inCone_of_mem _ _ ⟨i, by simpa using hg, rfl⟩
  · rw [Bool.not_eq_true] at hg
    rw [hg] at hx
    simp only [Bool.false_bne, List.any_eq_true, beq_iff_eq] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hct : c.typ = typ := by simpa using List.all_eq_true.1 htype c hc
    have hok : pilotOK c = true := by
      have := certs_ok
      interval_cases typ
      · exact List.all_eq_true.1 this.1 c hc
      · exact List.all_eq_true.1 this.2.1 c hc
      · exact List.all_eq_true.1 this.2.2 c hc
    simp only [pilotOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
    obtain ⟨⟨hcert, hsup⟩, -⟩ := hok
    rw [← hct]
    refine inCone_mono _ _ ?_ _ (cert_inCone _ _ _ _ hcert n W hn hW)
    rintro G ⟨g, hg, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    exact ⟨j, by simpa using hsup j hj, rfl⟩

/-- generator words with a tier-dependent generator set per tier -/
def wordSetL : List (Set Mat) → Set Mat
  | [] => {1}
  | S :: Ss => prodSet S (wordSetL Ss)

theorem word_inConeL : ∀ (l : List (Set Mat × Mat)), (∀ q ∈ l, InCone q.1 q.2) →
    InCone (wordSetL (l.map Prod.fst)) (l.map Prod.snd).prod
  | [], _ => inCone_of_mem _ _ (by simp [wordSetL])
  | q :: l, h => by
    simp only [List.map_cons, List.prod_cons, wordSetL]
    exact inCone_mul _ _ _ _ (h q List.mem_cons_self) (word_inConeL l (fun q' h' => h q' (List.mem_cons_of_mem _ h')))

/-- **GENERATOR-WORD-REDUCTION on the stored letters**: a word F · M_1 ⋯ M_k · E of stored letters, each tier with its
own size in the domain, is a nonnegative combination of generator words (first-type generator, middle-type generators,
last-type generator, same sizes) -/
theorem stored_word_inCone (W n0 nE : ℝ) (F : Nat) (hF : F < 79) (Ms : List (Nat × ℝ))
    (hMs : ∀ q ∈ Ms, q.1 < 728 ∧ 1 ≤ q.2 ∧ 2 * q.2 - 1 ≤ W) (E : Nat) (hE : E < 271)
    (h0 : 1 ≤ n0) (hW0 : 2 * n0 - 1 ≤ W) (hEn : 1 ≤ nE) (hWE : 2 * nE - 1 ≤ W) :
    InCone (prodSet (prodSet {G | ∃ g ∈ gensOf 0, G = mat (letterOf 0 g) n0 W}
        (wordSetL (Ms.map (fun q => {G | ∃ g ∈ gensOf 1, G = mat (letterOf 1 g) q.2 W}))))
        {G | ∃ g ∈ gensOf 2, G = mat (letterOf 2 g) nE W})
      (mat (letterOf 0 F) n0 W * (Ms.map (fun q => mat (letterOf 1 q.1) q.2 W)).prod * mat (letterOf 2 E) nE W) := by
  apply inCone_mul _ _ _ _ _ (letter_inCone 2 (by norm_num) E hE nE W hEn hWE)
  apply inCone_mul _ _ _ _ (letter_inCone 0 (by norm_num) F hF n0 W h0 hW0)
  have := word_inConeL (Ms.map (fun q => (({G | ∃ g ∈ gensOf 1, G = mat (letterOf 1 g) q.2 W} : Set Mat),
    mat (letterOf 1 q.1) q.2 W))) (by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      exact letter_inCone 1 (by norm_num) q.1 (hMs q hq).1 q.2 W (hMs q hq).2.1 (hMs q hq).2.2)
  simpa [List.map_map, Function.comp_def] using this

/-- **nonnegativity of all words from the generator words** (the cone part of Lemma S55): if an entry is nonnegative on
every generator word, it is nonnegative on every stored word with sizes in the domain -/
theorem stored_word_entry_nonneg (W n0 nE : ℝ) (F : Nat) (hF : F < 79) (Ms : List (Nat × ℝ))
    (hMs : ∀ q ∈ Ms, q.1 < 728 ∧ 1 ≤ q.2 ∧ 2 * q.2 - 1 ≤ W) (E : Nat) (hE : E < 271)
    (h0 : 1 ≤ n0) (hW0 : 2 * n0 - 1 ≤ W) (hEn : 1 ≤ nE) (hWE : 2 * nE - 1 ≤ W) (a b : Fin 20)
    (hgen : ∀ G ∈ prodSet (prodSet {G | ∃ g ∈ gensOf 0, G = mat (letterOf 0 g) n0 W}
        (wordSetL (Ms.map (fun q => {G | ∃ g ∈ gensOf 1, G = mat (letterOf 1 g) q.2 W}))))
        {G | ∃ g ∈ gensOf 2, G = mat (letterOf 2 g) nE W}, 0 ≤ G a b) :
    0 ≤ (mat (letterOf 0 F) n0 W * (Ms.map (fun q => mat (letterOf 1 q.1) q.2 W)).prod * mat (letterOf 2 E) nE W) a b :=
  entry_nonneg_of_inCone _ _ (stored_word_inCone W n0 nE F hF Ms hMs E hE h0 hW0 hEn hWE) a b hgen

end EL.Cone
