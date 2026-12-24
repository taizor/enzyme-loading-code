/-
  Phase 33: Proposition S137 in full (closed words without a rise, level-1 last letters).

  Reduction of (C1) at the cut L - 1.  The 22 U parts with a (C1) certificate in v2.31 and the 32 alive vectors
  u + (t_K1 ∓ t_c, 0, 0) of the 8 coupled generators all lie in the cone of 9 vectors (8 U parts and one alive vector,
  S137C1Data): only these 9 carry certificates (`cone_C1p`, S137C1Cert*); every other vector is placed in a
  triangle of them (Cramer numerators, Kronecker checks on Dom, `memC_C1p`).

  * U-free generators: the U term vanishes.
  * Generators with a U triangle: U term ≥ 0 by (C1) at the cut L - 1 (`U_cases`: the U ratio of a prefix of
    length m + 2 lies in `Horig n W (m + 2)`).
  * Coupled generators: alive (K or P part ≠ 0): U + K ≥ s_f + y·s + t_K1 - |t_c| ≥ 0 by (C1) of both alive
    vectors; dead: `dead_inv` at length m + 2 with the stop coefficient bound `A2_bound` (A₂ x ≤ z²) and the
    checks u ≥ 0, s_f x ≥ M z² (x = (c + 1)(W + 2) - 1, z = W + 1, M the larger component).
-/
import EnzymeLoadingLean.S137
import EnzymeLoadingLean.S137Dead
import EnzymeLoadingLean.S137C1CertA
import EnzymeLoadingLean.S137C1CertB
import EnzymeLoadingLean.S137C1CertC

set_option Elab.async false

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.S91 EL.PrefixKP EL.Path EL.S82 EL.KPStep EL.S137D EL.S91U

/-! ### the cone of 9 vectors -/

def cvD (i : Nat) : UData := cUs.getD i ⟨[], [], []⟩

def cvP (i j : Nat) : Poly := if j = 0 then (cvD i).sf else if j = 1 then (cvD i).s1 else (cvD i).s2

def cvT (i j : Nat) : KE := .fac 3 (cvP i j)

noncomputable def cv (i j : Nat) (a b c W : ℝ) : ℝ := Poly.eval (v3 a b c W) (cvP i j)

theorem evR_cvT (a b c W : ℝ) (i j : Nat) : evR (yv a b c W) (cvT i j) = cv i j a b c W := by
  simp only [cvT, evR, yv3, cv]

theorem certs1_all (i : Nat) (hi : i < 9) : EL.S137C.certsOK1 (cvD i) (cCs.getD i []) = true := by
  interval_cases i
  · exact cert1_0
  · exact cert1_1
  · exact cert1_2
  · exact cert1_3
  · exact cert1_4
  · exact cert1_5
  · exact cert1_6
  · exact cert1_7
  · exact cert1_8

/-- (C1) at the cut L - 1 of the 9 cone vectors, at (a, b, c) = (n_{m+1}, n_{m+2}, n_{m+3}) -/
theorem cone_C1p (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (i : Nat) (hi : i < 9) :
    C1p n W (m + 2) (cv i 0 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (cv i 1 (n (m + 1)) (n (m + 2)) (n (m + 3)) W)
      (cv i 2 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) := by
  have h := EL.S137C.C1p_of_certs1 (cvD i) (cCs.getD i []) (certs1_all i hi) n hn m W hW
  simpa only [cv, cvP, v3_eq, if_pos rfl, show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide,
    show (2 : Nat) ≠ 1 from by decide, if_false, if_true] using h

def ctriT (t : Nat) : Nat × Nat × Nat × Bool := ctris.getD t (0, 0, 0, true)

/-- a triangle of the cone: indices < 9, positive oriented determinant -/
def ctriOK (t : Nat) : Bool :=
  let q := ctriT t
  decide (q.1 < 9) && decide (q.2.1 < 9) && decide (q.2.2.1 < 9) &&
    posA (orE q.2.2.2 (det3T (cvT q.1) (cvT q.2.1) (cvT q.2.2.1)))

set_option maxRecDepth 100000 in
theorem ctri_all : (List.range ctris.length).all ctriOK = true := by decide +kernel

/-- membership in triangle t of the cone -/
def memC (v : Nat → KE) (t : Nat) : Bool :=
  let q := ctriT t
  decide (t < ctris.length) &&
  chkA (orE q.2.2.2 (det3T v (cvT q.2.1) (cvT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (cvT q.1) v (cvT q.2.2.1))) &&
  chkA (orE q.2.2.2 (det3T (cvT q.1) (cvT q.2.1) v))

theorem memC_C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (a b c : ℝ) (hD : Dom a b c W) (v : Nat → KE) (t : Nat)
    (h : memC v t = true) (hB : ∀ i < 9, C1p n W m (cv i 0 a b c W) (cv i 1 a b c W) (cv i 2 a b c W)) :
    C1p n W m (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2)) := by
  simp only [memC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, h1⟩, h2⟩, h3⟩ := h
  have hT := List.all_eq_true.1 ctri_all t (List.mem_range.2 ht)
  simp only [ctriOK, Bool.and_eq_true, decide_eq_true_eq] at hT
  generalize ctriT t = q at h1 h2 h3 hT
  obtain ⟨i, j, k, o⟩ := q
  simp only at h1 h2 h3 hT
  obtain ⟨⟨⟨hi, hj⟩, hk⟩, hT⟩ := hT
  have hD0 := posA_sound _ hT a b c W hD
  have n1 := chkA_sound _ h1 a b c W hD
  have n2 := chkA_sound _ h2 a b c W hD
  have n3 := chkA_sound _ h3 a b c W hD
  simp only [evR_orE, evR_det3T, evR_cvT] at hD0 n1 n2 n3
  intro y hy
  have X1 := hB i hi y hy
  have X2 := hB j hj y hy
  have X3 := hB k hk y hy
  have key := cramerL 1 y.1 y.2 (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2))
    (cv i 0 a b c W) (cv i 1 a b c W) (cv i 2 a b c W) (cv j 0 a b c W) (cv j 1 a b c W) (cv j 2 a b c W)
    (cv k 0 a b c W) (cv k 1 a b c W) (cv k 2 a b c W)
  simp only [one_mul] at key
  refine finish3 _ _ _ _ _ _ _ _ key X1 X2 X3 ?_
  cases o
  · right; simp at hD0 n1 n2 n3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; simp at hD0 n1 n2 n3; exact ⟨hD0, n1, n2, n3⟩

/-! ### the checks of the 42 generators -/

/-- the U vector of a generator -/
def uvT (k : Nat) (j : Nat) : KE := colT k (1 + j)

/-- the alive vector of a generator: side 0 (K: t_c = state 4, t_K1 = 5), side 1 (P: p = 7, q₂ = 9), sign s -/
def avT1 (k side : Nat) (s : Int) (j : Nat) : KE :=
  if j = 0 then .add (colT k 1) (.add (colT k (if side = 0 then 5 else 9))
    (.mul (.fac 3 (cP (-s))) (colT k (if side = 0 then 4 else 7))))
  else colT k (1 + j)

/-- x = (c + 1)(W + 2) - 1 and z = W + 1 as polynomials in (a, b, c, W) -/
def xP4 : Poly := [(1, [0, 0, 1, 1]), (2, [0, 0, 1]), (1, [0, 0, 0, 1]), (1, [])]
def zP4 : Poly := [(1, [0, 0, 0, 1]), (1, [])]

/-- a dead coupled generator: u_big - u_small ≥ 0, u_small ≥ 0, s_f x - u_big z² ≥ 0 -/
def deadOK1 (k bg : Nat) : Bool :=
  decide (bg = 2 ∨ bg = 3) &&
  chkA (.add (colT k bg) (negE (colT k (5 - bg)))) && chkA (colT k (5 - bg)) &&
  chkA (.add (.mul (colT k 1) (.fac 3 xP4)) (negE (.mul (colT k bg) (.mul (.fac 3 zP4) (.fac 3 zP4)))))

def uFree (k : Nat) : Bool :=
  isZ (entryP (EL.Cone.letterOf 2 k) 1 19) && isZ (entryP (EL.Cone.letterOf 2 k) 2 19) &&
    isZ (entryP (EL.Cone.letterOf 2 k) 3 19)

/-- the class of a generator: U-free, a U triangle, or coupled (four alive triangles and the dead check) -/
def genOK (k : Nat) : Bool :=
  uFree k ||
  uHint.any (fun q => q.1 == k && memC (uvT k) q.2) ||
  (aHint.any (fun q => q.1 == k &&
      memC (avT1 k 0 1) (q.2.getD 0 0) && memC (avT1 k 0 (-1)) (q.2.getD 1 0) &&
      memC (avT1 k 1 1) (q.2.getD 2 0) && memC (avT1 k 1 (-1)) (q.2.getD 3 0)) &&
    dHint.any (fun q => q.1 == k && deadOK1 k (q.2 + 1)))

set_option maxRecDepth 100000 in
theorem gen_all : genL1.all genOK = true := by decide +kernel

/-! ### the U term of a prefix of length L -/

theorem U_cases (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hnW : ∀ s ≤ ws.length, n s ≤ W) (t : ℕ → ℝ) :
    (pre n W F ws 1 = 1 ∧ (pre n W F ws 2, pre n W F ws 3) ∈ Horig n W ws.length ∧
      Ut (pre n W F ws) t = t 1 + pre n W F ws 2 * t 2 + pre n W F ws 3 * t 3) ∨
    (pre n W F ws 1 = 0 ∧ Ut (pre n W F ws) t = 0) := by
  set L := ws.length
  have h := (prefix_inv n hn W (2 * PiT n L - 2) 1 le_rfl F hF ws hws
    (fun s hs => by have := PiT_mono n hn s L hs; linarith)
    (fun s hs => by have := hnW s hs; linarith)).1
  rcases h with ⟨e1, -, -, e4⟩ | ⟨e1, e2, e3⟩
  · left; exact ⟨e1, e4, by unfold Ut; rw [e1]; ring⟩
  · right; exact ⟨e1, by unfold Ut; rw [e1, e2, e3]; ring⟩

/-- **Proposition S137** (closed words without a rise): for T = m + 4 ≥ 4 and W ≥ W*, the value of every closed
level-1 word (every prefix of length m + 2, every one of the 42 level-1 last generators) is ≥ 0 -/
theorem S137_class (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : k ∈ genL1) :
    0 ≤ classVal1 n W F ws k := by
  obtain ⟨hK0, hP0, hKa, hPa⟩ := S137_KP n hn m W hW F hF ws hws hlen k hk
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha : 1 ≤ n (m + 1) := hn _
  have hb : 1 ≤ n (m + 2) := hn _
  have hc : 1 ≤ n (m + 3) := hn _
  have hP := PiT_pos n hn m
  have hD : Dom (n (m + 1)) (n (m + 2)) (n (m + 3)) W := ⟨ha, hb, hc, by nlinarith⟩
  have hnW : ∀ s ≤ ws.length, n s ≤ W := fun s hs => by
    have := W_ge_3n n hn m W hW s (by omega); have := hn s; linarith
  set a := n (m + 1)
  set b := n (m + 2)
  set c := n (m + 3)
  set t := fun x => ev (EL.Cone.letterOf 2 k) (n (ws.length + 1)) W x 19 with ht
  have hT : ∀ x, t x = evR (yv a b c W) (colT k x) := by
    intro x; rw [evR_colT, ht]; simp only [hlen]; rfl
  rw [classVal1_split]
  have hB := cone_C1p n hn m W hW
  have hU := U_cases n hn W F hF ws hws hnW t
  rw [hlen] at hU
  have hg := List.all_eq_true.1 gen_all k hk
  simp only [genOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  rcases hg with (hfree | ⟨q, -, rfl, hq⟩) | ⟨⟨q, -, ⟨⟨⟨⟨rfl, hq1⟩, hq2⟩, hq3⟩, hq4⟩⟩, ⟨d, -, ed, hd⟩⟩
  · -- U-free
    simp only [uFree, Bool.and_eq_true] at hfree
    obtain ⟨⟨z1, z2⟩, z3⟩ := hfree
    have e : ∀ x, x = 1 ∨ x = 2 ∨ x = 3 → t x = 0 := by
      intro x hx; rw [hT, evR_colT]; simp only [ev]
      rcases hx with rfl | rfl | rfl
      · exact isZ_sound _ _ z1
      · exact isZ_sound _ _ z2
      · exact isZ_sound _ _ z3
    rcases hU with ⟨-, -, hu⟩ | ⟨-, hu⟩
    · rw [hu, e 1 (by simp), e 2 (by simp), e 3 (by simp)]; linarith
    · rw [hu]; linarith
  · -- a U triangle
    have hC := memC_C1p n W (m + 2) a b c hD (uvT q.1) q.2 hq hB
    simp only [uvT, ← hT] at hC
    rcases hU with ⟨-, hy, hu⟩ | ⟨-, hu⟩
    · have := hC _ hy; rw [hu]; simp only at this; linarith
    · rw [hu]; linarith
  · -- coupled
    have A : ∀ side (s : Int) (tq : Nat), memC (avT1 q.1 side s) tq = true →
        C1p n W (m + 2) (t 1 + t (if side = 0 then 5 else 9) + (-s) * t (if side = 0 then 4 else 7)) (t 2) (t 3) := by
      intro side s tq h
      have hC := memC_C1p n W (m + 2) a b c hD _ tq h hB
      have e0 : evR (yv a b c W) (avT1 q.1 side s 0) =
          t 1 + t (if side = 0 then 5 else 9) + (-s) * t (if side = 0 then 4 else 7) := by
        simp only [avT1, ite_true, evR, yv3, ev_cP, hT]; push_cast; ring
      have e1 : evR (yv a b c W) (avT1 q.1 side s 1) = t 2 := by
        simp only [avT1, show (1 : Nat) ≠ 0 from by decide, ite_false, hT]
      have e2 : evR (yv a b c W) (avT1 q.1 side s 2) = t 3 := by
        simp only [avT1, show (2 : Nat) ≠ 0 from by decide, ite_false, hT]
      rw [e0, e1, e2] at hC; exact hC
    have K1 := A 0 1 _ hq1
    have K2 := A 0 (-1) _ hq2
    have P1 := A 1 1 _ hq3
    have P2 := A 1 (-1) _ hq4
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 from by decide, Int.cast_neg, Int.cast_one, neg_neg]
      at K1 K2 P1 P2
    rcases hU with ⟨e1, hy, hu⟩ | ⟨-, hu⟩
    · rw [hu]
      by_cases h4' : pre n W F ws 4 ≠ 0
      · have kk := hKa h4'
        have c1 := K1 _ hy; have c2 := K2 _ hy
        simp only at c1 c2
        rcases abs_cases (t 4) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at kk <;> linarith
      by_cases h7' : pre n W F ws 7 ≠ 0
      · have pp := hPa h7'
        have c1 := P1 _ hy; have c2 := P2 _ hy
        simp only at c1 c2
        rcases abs_cases (t 7) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at pp <;> linarith
      -- dead
      push Not at h4' h7'
      simp only [deadOK1, Bool.and_eq_true] at hd
      obtain ⟨⟨⟨hb0, d1⟩, d2⟩, d3⟩ := hd
      have hbg := of_decide_eq_true hb0
      have E1 := chkA_sound _ d1 a b c W hD
      have E2 := chkA_sound _ d2 a b c W hD
      have E3 := chkA_sound _ d3 a b c W hD
      simp only [evR, negE, yv3, ev_cP, ← hT] at E1 E2 E3
      have hx : Poly.eval (v3 a b c W) xP4 = (c + 1) * (W + 2) - 1 := by
        simp [xP4, Poly.eval, monoEval, v3]; ring
      have hz : Poly.eval (v3 a b c W) zP4 = W + 1 := by simp [zP4, Poly.eval, monoEval, v3]
      rw [hx, hz] at E3
      push_cast at E1 E2 E3
      have hW0 : 0 ≤ W := by linarith [hnW 0 (by omega), hn 0]
      have hx0 : 0 < (c + 1) * (W + 2) - 1 := by
        have := mul_le_mul (by linarith : (2 : ℝ) ≤ c + 1) (by linarith : (2 : ℝ) ≤ W + 2) (by norm_num) (by linarith)
        linarith
      -- the dead bound
      have key : ∀ ub us : ℝ, 0 ≤ us → us ≤ ub → max (t 2) (t 3) = ub → 0 ≤ t 2 → 0 ≤ t 3 →
          ub * ((W + 1) * (W + 1)) ≤ t 1 * ((c + 1) * (W + 2) - 1) →
          0 ≤ t 1 + pre n W F ws 2 * t 2 + pre n W F ws 3 * t 3 := by
        intro ub us hus hub hmax hu2 hu3 hE
        obtain ⟨τ, hτ, hdb, -⟩ := dead_inv n hn W (t 2) (t 3) hu2 hu3 F hF ws hws hnW e1 h4' h7'
        rw [hlen] at hτ hdb
        have hA2 := A2_bound n hn m W hW τ hτ
        rw [sq] at hA2
        have hA : 0 ≤ Am n τ (m + 2) := by linarith [Am_ge n hn τ (m + 2)]
        rw [hmax] at hdb
        have hub0 : 0 ≤ ub := le_trans hus hub
        have : Am n τ (m + 2) * ub * ((c + 1) * (W + 2) - 1) ≤ t 1 * ((c + 1) * (W + 2) - 1) := by
          have := mul_le_mul_of_nonneg_right hA2 hub0
          nlinarith
        have : Am n τ (m + 2) * ub ≤ t 1 := le_of_mul_le_mul_right this hx0
        linarith
      rcases hbg with h | h
      · have h' : d.2 = 1 := by omega
        simp only [h', Nat.reduceAdd, Nat.reduceSub] at E1 E2 E3
        have := key (t 2) (t 3) E2 (by linarith) (max_eq_left (by linarith)) (by linarith) E2 (by linarith)
        linarith
      · have h' : d.2 = 2 := by omega
        simp only [h', Nat.reduceAdd, Nat.reduceSub] at E1 E2 E3
        have := key (t 3) (t 2) E2 (by linarith) (max_eq_right (by linarith)) E2 (by linarith) (by linarith)
        linarith
    · rw [hu]; linarith

end EL.S92
