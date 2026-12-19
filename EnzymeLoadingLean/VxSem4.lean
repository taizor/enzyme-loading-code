/-
  Phase 12 (vertex classes, semantics 4): coverage of the stops and the bound h_{m+1}(d) ≤ s_f for one key.

  An entry (key, items) is accepted when every item passes `itemOK` (kernel) and `coverOK`: every non-carrier letter of
  every stop is dominated by a certified letter (`domBy`), and every point of H₀ by a certified point (`pdom`).
  `key_bound`: on an actual path (sizes ≥ 1, W ≥ W*, m ≥ 1) whose direction d = −s_U has the key's signs (opposite),
  h_{m+1}(d) ≤ s_f, by the chain decomposition (`chain_le`, `chain_stop`, `Cst_closed`).
-/
import EnzymeLoadingLean.VxSem3

namespace EL.Vx
open EL EL.Path EL.Chain EL.S64 EL.Support EL.Letters EL.LGen EL.TailCov EL.Tails EL.KPCov Finset

abbrev Entry := Item × Nat × List (Nat × Poly)

/-! ### coverage -/

def letCover (es : List Entry) (kind : Nat) (tauodd : Bool) (sl : Nat) (e1 e2 : Bool) : Bool :=
  (List.range 37).all (fun i => i == 6 || i == 7 || es.any (fun e => e.1.kind == kind && e.1.tauodd == tauodd &&
    e.1.sl == sl && decide (e.1.li < 37) && domBy e1 e2 i e.1.li))

def ptCover (es : List Entry) (e1 e2 : Bool) : Bool :=
  (List.range 9).all (fun k => es.any (fun e => e.1.kind == 1 && pdom e1 e2 k e.1.pt))

def h0Cover (es : List Entry) (tauodd : Bool) (e1 e2 : Bool) : Bool :=
  es.all (fun e => !(e.1.kind == 2 && e.1.tauodd == tauodd && e.1.sl == 1) ||
    ((letOf e.1.li).gc == 0 && (letOf e.1.li).gn == 0) ||
    (List.range 9).all (fun k => es.any (fun e' => e'.1.kind == 2 && e'.1.tauodd == tauodd && e'.1.sl == 1 &&
      e'.1.li == e.1.li &&
      pdom (if gpos (letOf e.1.li) then e1 else !e1) (if gpos (letOf e.1.li) then e2 else !e2) k e'.1.pt)))

def needSl (todd tauodd : Bool) : List Nat := if !todd && tauodd then [1, 3] else [0]

def coverOK (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  let todd := !key.1
  let g1 := key.2.1
  let g2 := key.2.2.1
  letCover es 0 false 0 g1 g2 && ptCover es (if todd then g1 else !g1) (if todd then g2 else !g2) &&
    [false, true].all (fun tauodd =>
      let e1 := if tauodd == todd then !g1 else g1
      let e2 := if tauodd == todd then !g2 else g2
      (needSl todd tauodd).all (fun sl => letCover es 2 tauodd sl e1 e2 && (sl != 1 || h0Cover es tauodd e1 e2)))

/-- all items of an entry -/
def entryOK (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  decide (key.2.1 ≠ key.2.2.1) && coverOK key es && es.all (fun e => itemOK sf s1p s2p key e.1 e.2.1 e.2.2)

/-! ### soundness of one item -/

theorem itemOK_sound (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) (h : itemOK sf s1p s2p key it D cert = true) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ g ∈ (ineq sf s1p s2p key it).2, 0 ≤ g.eval x) : 0 ≤ (ineq sf s1p s2p key it).1.eval x := by
  unfold itemOK at h
  have hg' : ∀ g ∈ (ineq sf s1p s2p key it).2.map Expr.toPoly, 0 ≤ Poly.eval x g := by
    intro g hgm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hgm
    rw [Expr.eval_toPoly]; exact hg e he
  have := EL.ULowM.certOK_sound x hx _ _ hg' D _ h
  rwa [Expr.eval_toPoly] at this

/-! ### common facts -/

theorem cut_m_vals (n : ℕ → ℝ) (m : ℕ) :
    PiT n m = (n 0 + 1) * Pim n m ∧ XT n m = (n 0 + 1) * Pim n m + S0r n m ∧
      ZT n m = 2 * ((n 0 + 1) * Pim n m) - 1 - ((n 0 + 1) * Pim n m + S0r n m) := by
  have hP : PiT n m = (n 0 + 1) * Pim n m := by unfold PiT Pim; exact prI_zero n (m + 1) (by omega)
  have hX : XT n m = (n 0 + 1) * Pim n m + S0r n m := by
    unfold XT S0r; rw [hP, WSI_bot_zero n _ (m + 1) (by omega)]; simp [oddW]
  have hs := XZ_sum n m
  exact ⟨hP, hX, by linarith⟩

/-- the direction from its moduli and signs -/
theorem dir_sgn (d : ℝ) : d = sgnR (decide (0 ≤ d)) |d| := by
  by_cases h : 0 ≤ d
  · simp [sgnR, h, abs_of_nonneg h]
  · simp [sgnR, h, abs_of_neg (not_le.1 h)]

theorem neg_pos_parts (g1 g2 : Bool) (hg : g1 ≠ g2) (A1 A2 : ℝ) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) :
    EL.Chain.negPart (sgnR g1 A1, sgnR g2 A2) = (if g1 then A2 else A1) ∧
      EL.Chain.posPart (sgnR g1 A1, sgnR g2 A2) = (if g1 then A1 else A2) := by
  cases g1 <;> cases g2 <;> simp_all [EL.Chain.negPart, EL.Chain.posPart, sgnR] <;> constructor <;>
    first | linarith | (apply max_eq_left; linarith) | (apply max_eq_right; linarith)

theorem flip_sgn (k : ℕ) (g1 g2 : Bool) (A1 A2 : ℝ) :
    flipPow k (sgnR g1 A1, sgnR g2 A2) =
      (sgnR (if k % 2 = 0 then g1 else !g1) A1, sgnR (if k % 2 = 0 then g2 else !g2) A2) := by
  unfold flipPow
  split_ifs <;> simp_all [sgnR] <;> cases g1 <;> cases g2 <;> simp

/-- the evaluated U part and moduli at a point whose fields are the path values -/
theorem ad_eval (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (q : Rg) (x : ℕ → ℝ) (hq : q.ev x = pathR n m W)
    (s1p s2p : List (Int × Nat)) (h1 : PG S3 14 s1p) (h2 : PG S3 14 s2p) (g1 g2 : Bool)
    (hg1 : g1 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p))
    (hg2 : g2 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p)) :
    (absd q s1p s2p g1 g2).1.eval x = |-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ∧
      (absd q s1p s2p g1 g2).2.eval x = |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p| := by
  have eb : q.b.eval x = n (m + 2) := by have := congrArg RgR.b hq; simpa [Rg.ev, pathR] using this
  have ec : q.c.eval x = n (m + 3) := by have := congrArg RgR.c hq; simpa [Rg.ev, pathR] using this
  have ez : q.z.eval x = W + 1 := by have := congrArg RgR.z hq; simpa [Rg.ev, pathR] using this
  have k1 := kz_eval x q.b q.c q.z _ _ W eb ec ez s1p h1
  have k2 := kz_eval x q.b q.c q.z _ _ W eb ec ez s2p h2
  simp only [absd, eval_sgn, Expr.eval_neg', k1, k2]
  have key : ∀ d : ℝ, sgnR (decide (0 ≤ d)) d = |d| := by
    intro d; by_cases h : 0 ≤ d
    · simp [sgnR, h, abs_of_nonneg h]
    · simp [sgnR, h, abs_of_neg (not_le.1 h)]
  rw [hg1, hg2]; exact ⟨key _, key _⟩

end EL.Vx
