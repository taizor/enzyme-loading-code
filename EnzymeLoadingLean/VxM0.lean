/-
  Phase 12 (vertex classes, m = 0): the short path T = 0 (tiers n₀, a, b, c).

  The chain has the stops τ = 1 (the letters of size a on the exact h₀) and τ = 0 ((a + 1) h₀(−d) + a Pn).
  Region U0 (variables 0..4: A, B, C, N0, Z): region U with S₀ = S₁ = 0, Π = 1, plus the extra last form of even T at
  L = 3: β = n₀ a (b + 1)(c + 1) + c (2 (a (b + 1) + b) + 1), δ = (b + 1) n₀ a.
-/
import EnzymeLoadingLean.VxClass

namespace EL.Vx
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm EL.ULow
  EL.ULowDom EL.ULowM EL.Chain EL.Letters Expr

def rgU0 : Rg := ⟨1 + var 0, 1 + var 1, 1 + var 2, 1 + var 3, 1, 0, 0, var 4⟩

def bx0 (q : Rg) : Expr := q.n0 * q.a * (q.b + 1) * (q.c + 1) + q.c * (2 * (q.a * (q.b + 1) + q.b) + 1)
def dx0 (q : Rg) : Expr := (q.b + 1) * q.n0 * q.a

def gU0 : List Expr :=
  rgU0.cutG false ++ [rgU0.z * rgU0.z - bx0 rgU0 * rgU0.z - (bx0 rgU0 - dx0 rgU0), rgU0.z - bx0 rgU0,
    rgU0.z * (rgU0.z - bx0 rgU0)]

/-- items at m = 0: kind 3 = stop on 1 (letter li, point pt of h₀), kind 4 = stop on 0 (point pt) -/
def ineq0 (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) : Expr × List Expr :=
  let g1 := key.2.1
  let g2 := key.2.2.1
  let big := key.2.2.2
  if it.kind = 3 then
    mkI sf s1p s2p g1 g2 big rgU0 gU0 (fun ad => letH0 (letOf it.li) rgU0.a rgU0.n0 g1 g2 ad it.pt)
  else
    mkI sf s1p s2p g1 g2 big rgU0 gU0 (fun ad => (rgU0.a + 1) * h0v it.pt rgU0.n0 (!g1) (!g2) ad + rgU0.a * PnE g1 ad)

def itemOK0 (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) : Bool :=
  let fg := ineq0 sf s1p s2p key it
  certOK fg.1.toPoly (fg.2.map Expr.toPoly) D (cert.map (fun q => ([q.1], q.2)))

/-- coverage at m = 0: every non-carrier letter dominated by a certified letter of kind 3 whose points cover H₀ (or
whose multiplier is 0), and every point of H₀ (direction −d) by a certified point of kind 4 -/
def coverOK0 (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  let g1 := key.2.1
  let g2 := key.2.2.1
  (List.range 37).all (fun i => i == 6 || i == 7 || es.any (fun e => e.1.kind == 3 && decide (e.1.li < 37) &&
    domBy g1 g2 i e.1.li)) &&
  es.all (fun e => !(e.1.kind == 3) || ((letOf e.1.li).gc == 0 && (letOf e.1.li).gn == 0) ||
    (List.range 9).all (fun k => es.any (fun e' => e'.1.kind == 3 && e'.1.li == e.1.li &&
      pdom (if gpos (letOf e.1.li) then g1 else !g1) (if gpos (letOf e.1.li) then g2 else !g2) k e'.1.pt))) &&
  (List.range 9).all (fun k => es.any (fun e => e.1.kind == 4 && pdom (!g1) (!g2) k e.1.pt))

def entryOK0 (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (es : List Entry) : Bool :=
  decide (key.2.1 ≠ key.2.2.1) && coverOK0 key es && es.all (fun e => itemOK0 sf s1p s2p key e.1 e.2.1 e.2.2)

/-! ### semantics -/

def x0 (n : ℕ → ℝ) (W : ℝ) : ℕ → ℝ
  | 0 => n 1 - 1
  | 1 => n 2 - 1
  | 2 => n 3 - 1
  | 3 => n 0 - 1
  | 4 => W + 1
  | _ => 0

theorem x0_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (hW : WstarT n (0 + 4) ≤ W) : ∀ i, 0 ≤ x0 n W i := by
  have hz := z_nonneg n hn 0 W hW
  intro i; rcases i with _ | _ | _ | _ | _ | i <;> simp [x0] <;> linarith [hn 1, hn 2, hn 3, hn 0]

theorem rgU0_ev (n : ℕ → ℝ) (W : ℝ) : rgU0.ev (x0 n W) = pathR n 0 W := by
  have hP : Pim n 0 = 1 := by simp [Pim, prI_self]
  have hS0 : S0r n 0 = 0 := by simp [S0r, WSI_empty]
  have hS1 : S1r n 0 = 0 := by simp [S1r, WSI_empty]
  simp only [Rg.ev, rgU0, pathR, hP, hS0, hS1, RgR.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [x0]

theorem betaExtra_m0 (n : ℕ → ℝ) : betaExtra n 3 = n 0 * n 1 * (n 2 + 1) * (n 3 + 1) +
    n 3 * (2 * (n 1 * (n 2 + 1) + n 2) + 1) := by
  unfold betaExtra e2 P
  simp [prI, Finset.prod_Ico_succ_top, Finset.sum_filter, show ¬ Even 1 by decide, show Even 2 by decide]
  ring

theorem deltaExtra_m0 (n : ℕ → ℝ) : deltaExtra n 3 = (n 2 + 1) * n 0 * n 1 := by
  unfold deltaExtra
  simp [prI]; ring

theorem gU0_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (hW : WstarT n (0 + 4) ≤ W) :
    ∀ g ∈ gU0, 0 ≤ g.eval (x0 n W) := by
  have hq := rgU0_ev n W
  have hz := z_nonneg n hn 0 W hW
  intro g hg
  simp only [gU0, List.mem_append] at hg
  rcases hg with hg | hg
  · exact cutG_nonneg n hn 0 W hW rgU0 (x0 n W) hq g (by simpa using hg)
  · have hW' := hW
    unfold WstarT at hW'
    rw [show 0 + 4 - 1 = 0 + 3 by omega] at hW'
    rw [if_neg (by decide)] at hW'
    obtain ⟨-, -, -, hzx, hQx⟩ := wstar_bounds_even n 0 hn (by decide) W hW'
    unfold Q at hQx
    have ebx : (bx0 rgU0).eval (x0 n W) = betaExtra n 3 := by
      rw [betaExtra_m0]; simp [bx0, rgU0, x0]
    have edx : (dx0 rgU0).eval (x0 n W) = deltaExtra n 3 := by
      rw [deltaExtra_m0]; simp [dx0, rgU0, x0]
    have ez : rgU0.z.eval (x0 n W) = W + 1 := by simp [rgU0, x0]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [Expr.eval_sub', Expr.eval_mul', ez, ebx, edx]
    · nlinarith
    · simpa using hzx
    · exact mul_nonneg hz (by simpa using hzx)

theorem itemOK0_sound (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat)
    (cert : List (Nat × Poly)) (h : itemOK0 sf s1p s2p key it D cert = true) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ g ∈ (ineq0 sf s1p s2p key it).2, 0 ≤ g.eval x) : 0 ≤ (ineq0 sf s1p s2p key it).1.eval x := by
  unfold itemOK0 at h
  have hg' : ∀ g ∈ (ineq0 sf s1p s2p key it).2.map Expr.toPoly, 0 ≤ Poly.eval x g := by
    intro g hgm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hgm
    rw [Expr.eval_toPoly]; exact hg e he
  have := certOK_sound x hx _ _ hg' D _ h
  rwa [Expr.eval_toPoly] at this

/-- **h₁(d) ≤ s_f on a key certified at m = 0** -/
theorem key_bound0 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (hW : WstarT n (0 + 4) ≤ W)
    (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
    (g1 g2 big : Bool) (es : List Entry) (hE : entryOK0 sf s1p s2p (true, g1, g2, big) es = true)
    (hg1 : g1 = decide (0 ≤ -kEval (tv (n 2) (n 3) W) s1p))
    (hg2 : g2 = decide (0 ≤ -kEval (tv (n 2) (n 3) W) s2p))
    (hbig : big = decide (|-kEval (tv (n 2) (n 3) W) s1p| ≤ |-kEval (tv (n 2) (n 3) W) s2p|)) :
    hT n 1 (-kEval (tv (n 2) (n 3) W) s1p, -kEval (tv (n 2) (n 3) W) s2p) ≤ kEval (tv (n 2) (n 3) W) sf := by
  simp only [entryOK0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  obtain ⟨⟨hne, hcov⟩, hall⟩ := hE
  simp only [coverOK0, Bool.and_eq_true] at hcov
  obtain ⟨⟨hcl, hch⟩, hcp⟩ := hcov
  set d1 := -kEval (tv (n 2) (n 3) W) s1p
  set d2 := -kEval (tv (n 2) (n 3) W) s2p
  set A1 := |d1|
  set A2 := |d2|
  set f := kEval (tv (n 2) (n 3) W) sf
  have hq := rgU0_ev n W
  have hx := x0_nonneg n hn W hW
  have hG := gU0_nonneg n hn W hW
  obtain ⟨ea1, ea2⟩ := ad_eval n 0 W rgU0 (x0 n W) hq s1p s2p h1p h2p g1 g2 hg1 hg2
  have eb : rgU0.b.eval (x0 n W) = n 2 := by simp [rgU0, x0]
  have ec : rgU0.c.eval (x0 n W) = n 3 := by simp [rgU0, x0]
  have ez : rgU0.z.eval (x0 n W) = W + 1 := by simp [rgU0, x0]
  have ea : rgU0.a.eval (x0 n W) = n 1 := by simp [rgU0, x0]
  have en0 : rgU0.n0.eval (x0 n W) = n 0 := by simp [rgU0, x0]
  have hbn : 0 ≤ (if big then A2 else A1) - (if big then A1 else A2) := by
    rw [hbig]; by_cases h : A1 ≤ A2
    · simp only [decide_eq_true h, ite_true]; linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]; linarith [not_le.1 h]
  -- every certified item: C ≤ f
  have hitem : ∀ e ∈ es, (ineq0 sf s1p s2p (true, g1, g2, big) e.1).1.eval (x0 n W) ≥ 0 := by
    intro e he
    apply itemOK0_sound sf s1p s2p _ e.1 e.2.1 e.2.2 (hall e he) _ hx
    unfold ineq0
    split_ifs
    · exact mkI_gens sf s1p s2p g1 g2 big rgU0 gU0 _ [] (x0 n W) hG (by simp) A1 A2 ea1 ea2 (abs_nonneg _)
        (abs_nonneg _) hbn
    · exact mkI_gens sf s1p s2p g1 g2 big rgU0 gU0 _ [] (x0 n W) hG (by simp) A1 A2 ea1 ea2 (abs_nonneg _)
        (abs_nonneg _) hbn
  have hfe : (kz sf rgU0.b rgU0.c (rgU0.z - 1)).eval (x0 n W) = f := kz_eval _ _ _ _ _ _ W eb ec ez sf hf
  have hd : (d1, d2) = (sgnR g1 A1, sgnR g2 A2) := by
    rw [hg1, hg2]; exact Prod.ext (dir_sgn d1) (dir_sgn d2)
  have hopp : Opp (d1, d2) := by
    unfold Opp; simp only
    by_cases h1 : 0 ≤ d1 <;> by_cases h2 : 0 ≤ d2
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
    · nlinarith [not_le.1 h2]
    · nlinarith [not_le.1 h1]
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
  have hc := chain_le n hn 1 (d1, d2) hopp
  obtain ⟨τ, hτ, hB⟩ := chain_stop n hn 1 (d1, d2)
  refine le_trans hc (le_trans hB ?_)
  rw [hd]
  rcases Nat.lt_or_eq_of_le hτ with hlt | rfl
  · -- the stop on 0
    obtain rfl : τ = 0 := by omega
    have hflip : flipPow (1 - 0) (sgnR g1 A1, sgnR g2 A2) = (sgnR (!g1) A1, sgnR (!g2) A2) := by
      rw [flip_sgn]; rfl
    rw [Cst_closed n 0 1 _ (Nat.zero_le _), Cst_self, if_pos rfl, seg_cut n 0 0 le_rfl, hflip]
    obtain ⟨hneg, hpos⟩ := neg_pos_parts g1 g2 hne A1 A2 (abs_nonneg _) (abs_nonneg _)
    rw [hneg, hpos]
    have eL : Lam n 0 0 = 1 := by simp [Lam, prI_self]
    have e1 : E1 n 0 0 = 0 := by simp [E1, WSI_empty]
    have e2 : E2 n 0 0 = 0 := by simp [E2, WSI_empty]
    rw [eL, e1, e2]
    set Pn := if g1 then A2 else A1
    have ha : 0 < n 1 + 1 := by linarith [hn 1]
    have hpt : ∀ k < 9, (n 1 + 1) * ip (sgnR (!g1) A1, sgnR (!g2) A2) (ptR k (n 0)) + n 1 * Pn ≤ f := by
      intro k hk
      have hc := List.all_eq_true.1 hcp k (List.mem_range.2 hk)
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, he, hk4, hd'⟩ := hc
      have hdom := ip_pt_dom (!g1) (!g2) A1 A2 (n 0) (abs_nonneg _) (abs_nonneg _) (hn 0) k e.1.pt hd'
      have hi := hitem e he
      have h3 : e.1.kind ≠ 3 := by omega
      simp only [ineq0, h3, ite_false, mkI_eval, hfe, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one,
        eval_h0v, ea, en0, ea1, ea2, PnE] at hi
      have hPn : (if g1 then (absd rgU0 s1p s2p g1 g2).2 else (absd rgU0 s1p s2p g1 g2).1).eval (x0 n W) = Pn := by
        show _ = (if g1 then A2 else A1)
        cases g1 <;> simp only [ite_true, ite_false, Bool.false_eq_true, ea1, ea2] <;> rfl
      rw [hPn] at hi
      have := mul_le_mul_of_nonneg_left hdom (le_of_lt ha)
      linarith
    have hh : hT n 0 (sgnR (!g1) A1, sgnR (!g2) A2) ≤ (f - n 1 * Pn) / (n 1 + 1) := by
      unfold hT; apply h_le; intro p hp
      obtain ⟨k, hk, rfl⟩ := H0_pts (n 0) p hp
      rw [le_div_iff₀ ha]; have := hpt k hk; linarith
    have := mul_le_mul_of_nonneg_left hh (le_of_lt ha)
    rw [mul_div_cancel₀ _ (ne_of_gt ha)] at this
    linarith
  · -- the stop on 1
    rw [Cst_self, if_neg (by omega)]
    show NC n 0 (sgnR g1 A1, sgnR g2 A2) ≤ f
    unfold NC; apply Finset.sup'_le; intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨h6, h7⟩ := noncarrier_ne i hi
    have hc := List.all_eq_true.1 hcl i.val (List.mem_range.2 i.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq, h6, h7, false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨e, he, ⟨⟨hk3, hj⟩, hdm⟩⟩ := hc
    set j : Fin 37 := ⟨e.1.li, hj⟩
    have k1 := K_dom n hn 0 i j g1 g2 A1 A2 (abs_nonneg _) (abs_nonneg _) hdm
    refine le_trans k1 ?_
    have hje : letOf e.1.li = L j := letOf_L j
    -- the certified value of an item of kind 3 with the letter j
    have hval : ∀ e' ∈ es, e'.1.kind = 3 → e'.1.li = e.1.li →
        letH0R (L j) (n 1) (n 0) g1 g2 A1 A2 e'.1.pt ≤ f := by
      intro e' he' hk' hli
      have hi := hitem e' he'
      simp only [ineq0, hk', ite_true, mkI_eval, hfe, eval_letH0, ea, en0, ea1, ea2, hli, hje] at hi
      linarith
    apply K_le_letH0 n hn j g1 g2 A1 A2 f
    intro k hk
    have hch' := List.all_eq_true.1 hch e he
    simp only [hk3, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hch'
    rcases hch' with hz | hcv
    · have := hval e he hk3 rfl
      have heq : letH0R (L j) (n 1) (n 0) g1 g2 A1 A2 k = letH0R (L j) (n 1) (n 0) g1 g2 A1 A2 e.1.pt := by
        rw [← hje]; simp [letH0R, hz.1, hz.2]
      rw [heq]; exact this
    · have hk2 := List.all_eq_true.1 hcv k (List.mem_range.2 hk)
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk2
      obtain ⟨e', he', ⟨⟨hk', hli⟩, hpd⟩⟩ := hk2
      rw [hje] at hpd
      exact le_trans (letH0R_dom j (n 1) (n 0) (hn 1) (hn 0) g1 g2 A1 A2 (abs_nonneg _) (abs_nonneg _) k e'.1.pt hpd)
        (hval e' he' hk' hli)

/-! ### the class test at m = 0 -/

/-- one key at m = 0 (par = true): a Phase 11 certificate or an m = 0 vertex entry -/
def keyOK0 (u : Nat) (mp : List MCert) (vx0 : List VEntry) (key : Bool × Bool × Bool × Bool) : Bool :=
  let p := upOf u
  mp.any (fun e => caseList.getD e.1 (false, false, false, false) == key &&
      certOK (caseTG p.1 p.2.1 p.2.2 key).1 (caseTG p.1 p.2.1 p.2.2 key).2 e.2.1 e.2.2) ||
    vx0.any (fun v => v.1 == key && entryOK0 p.1 p.2.1 p.2.2 key v.2)

/-- the keys with par = true (indices 8..15 of caseList) -/
def vcls0OK (u : Nat) (mp : List MCert) (vx0 : List VEntry) : Bool :=
  (List.range 8).all (fun k => keyOK0 u mp vx0 (caseList.getD (k + 8) (false, false, false, false)))

theorem keyOK0_of_vx (u : Nat) (mp : List MCert) (vx0 : List VEntry) (v : VEntry) (hv : v ∈ vx0)
    (h : entryOK0 (upOf u).1 (upOf u).2.1 (upOf u).2.2 v.1 v.2 = true) : keyOK0 u mp vx0 v.1 = true := by
  unfold keyOK0; rw [Bool.or_eq_true]; right; rw [List.any_eq_true]
  exact ⟨v, hv, by simp only [beq_self_eq_true, Bool.true_and]; exact h⟩

theorem vcls0OK_of (u : Nat) (mp : List MCert) (vx0 : List VEntry)
    (h : ∀ k < 8, keyOK0 u mp vx0 (caseList.getD (k + 8) (false, false, false, false)) = true) :
    vcls0OK u mp vx0 = true := by
  unfold vcls0OK; rw [List.all_eq_true]; intro k hk; exact h k (List.mem_range.1 hk)

theorem key_index (s1 s2 big : Bool) :
    caseList.getD ((if s1 then 0 else 4) + (if s2 then 0 else 2) + (if big then 0 else 1) + 8)
      (false, false, false, false) = (true, s1, s2, big) := by
  cases s1 <;> cases s2 <;> cases big <;> rfl

set_option maxRecDepth 20000 in
/-- **C1U for a vertex class at m = 0** -/
theorem C1U_of_vx0 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (hW : WstarT n (0 + 4) ≤ W)
    (u : Nat) (hu : u < 1716) (mp : List MCert) (vx0 : List VEntry) (h : vcls0OK u mp vx0 = true) : C1U n W 0 u := by
  intro y hy
  have hq : gd TailData.uRepC u 0 < 2907 := by
    have := List.all_eq_true.1 urep_lt u (List.mem_range.2 hu); simpa using this
  have hg := (ct_rep _ hq).2
  have hf := hg 0 (by norm_num); have h1p := hg 1 (by norm_num); have h2p := hg 2 (by norm_num)
  set sf := (ct (gd TailData.uRepC u 0)).getD 0 []
  set s1p := (ct (gd TailData.uRepC u 0)).getD 1 []
  set s2p := (ct (gd TailData.uRepC u 0)).getD 2 []
  set d1 := -kEval (tv (n 2) (n 3) W) s1p; set d2 := -kEval (tv (n 2) (n 3) W) s2p
  have hpar : decide (Odd (0 + 1)) = true := by decide
  set key := (true, decide (0 ≤ d1), decide (0 ≤ d2), decide (|d1| ≤ |d2|))
  have hk := List.all_eq_true.1 h ((if decide (0 ≤ d1) then 0 else 4) + (if decide (0 ≤ d2) then 0 else 2) +
    (if decide (|d1| ≤ |d2|) then 0 else 1)) (List.mem_range.2 (by split_ifs <;> omega))
  rw [key_index] at hk
  simp only [keyOK0, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  have hbound : hT n 1 (d1, d2) ≤ kEval (tv (n 2) (n 3) W) sf := by
    rcases hk with ⟨e, -, hke, hc⟩ | ⟨v, -, hkv, hv⟩
    · have := hT_le_of_case n hn 0 W hW sf s1p s2p hf h1p h2p e.2.1 e.2.2 (by rw [hpar]; exact hc)
      simpa using this
    · exact key_bound0 n hn W hW sf s1p s2p hf h1p h2p _ _ _ v.2 hv rfl rfl rfl
  have hle := le_h (Ht n 1) (Ht_ne n _) (d1, d2) y (by rw [← Horig_eq n W]; exact hy)
  unfold hT at hbound
  unfold ip at hle; simp only at hle
  simp only [d1, d2] at hle
  linarith

end EL.Vx
