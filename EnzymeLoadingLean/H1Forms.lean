/-
  Phase 15 (Prop S59, H1 for every T): the even/odd weighted sums, the sequences c, d, Π in terms of them,
  the one-step shift of a path (dropping tier 0), and the closed forms of the last forms in terms of c and d.

  Notation: sh n = (u ↦ n (u + 1)) is the path without its first tier.
    Ev k = Σ_{even j < k} n_j prI (j+1) k,  Od k = Σ_{odd j < k} n_j prI (j+1) k;
    c_k = Ev k + [k even], d_k = Od k + [k odd], Π_k = c_k + d_k;
    d_{k+1}(n) = c_k(sh n),  c_{k+1}(n) = n_0 Π_k(sh n) + d_k(sh n),  Π_{k+1}(n) = (n_0 + 1) Π_k(sh n).
-/
import EnzymeLoadingLean.BothG
import EnzymeLoadingLean.H1Mono

namespace EL.H1
open Finset EL.Path

/-- the path without its first tier -/
def sh (n : ℕ → ℝ) : ℕ → ℝ := fun u => n (u + 1)

@[simp] theorem sh_apply (n : ℕ → ℝ) (u : ℕ) : sh n u = n (u + 1) := rfl

variable (n : ℕ → ℝ)

/-! ## Even and odd weighted sums -/

def Ev (k : ℕ) : ℝ := WSI n (evenW n) 0 k
def Od (k : ℕ) : ℝ := WSI n (oddW n) 0 k

theorem Ev_succ (k : ℕ) : Ev n (k + 1) = (n k + 1) * Ev n k + evenW n k := WSI_succ n _ 0 k (Nat.zero_le k)
theorem Od_succ (k : ℕ) : Od n (k + 1) = (n k + 1) * Od n k + oddW n k := WSI_succ n _ 0 k (Nat.zero_le k)

theorem c_EO (k : ℕ) : c n k = Ev n k + (if Even k then 1 else 0) := by
  induction k with
  | zero => simp [c, Pi, d, Ev, WSI_empty, prI_self]
  | succ k ih =>
    rw [c_succ, ih, Ev_succ]
    unfold evenW
    rcases Nat.even_or_odd k with h | h
    · have h1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.2 h.add_one
      simp [h, h1, h.neg_one_pow]; ring
    · have h1 : Even (k + 1) := h.add_one
      simp [Nat.not_even_iff_odd.2 h, h1, h.neg_one_pow]

theorem d_EO (k : ℕ) : d n k = Od n k + (if Odd k then 1 else 0) := by
  induction k with
  | zero => simp [d, Od, WSI_empty]
  | succ k ih =>
    rw [show d n (k + 1) = (n k + 1) * d n k + (-1) ^ k from rfl, ih, Od_succ]
    unfold oddW
    rcases Nat.even_or_odd k with h | h
    · have h1 : Odd (k + 1) := h.add_one
      simp [h1, Nat.not_odd_iff_even.2 h, h.neg_one_pow]
    · have h1 : ¬ Odd (k + 1) := Nat.not_odd_iff_even.2 h.add_one
      simp [h, h1, h.neg_one_pow]; ring

theorem Pi_cd (k : ℕ) : Pi n k = c n k + d n k := by simp [c]

/-! ## Recursions with explicit parity -/

theorem c_ev (m : ℕ) : c n (2 * m + 1) = (n (2 * m) + 1) * c n (2 * m) - 1 := by
  rw [c_succ, (show Even (2 * m) from ⟨m, by ring⟩).neg_one_pow]
theorem c_od (m : ℕ) : c n (2 * m + 2) = (n (2 * m + 1) + 1) * c n (2 * m + 1) + 1 := by
  rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, c_succ, (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]; ring
theorem d_ev (m : ℕ) : d n (2 * m + 1) = (n (2 * m) + 1) * d n (2 * m) + 1 := by
  rw [show d n (2 * m + 1) = (n (2 * m) + 1) * d n (2 * m) + (-1) ^ (2 * m) from rfl,
    (show Even (2 * m) from ⟨m, by ring⟩).neg_one_pow]
theorem d_od (m : ℕ) : d n (2 * m + 2) = (n (2 * m + 1) + 1) * d n (2 * m + 1) - 1 := by
  rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring,
    show d n (2 * m + 1 + 1) = (n (2 * m + 1) + 1) * d n (2 * m + 1) + (-1) ^ (2 * m + 1) from rfl,
    (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]; ring

/-! ## Shift (dropping tier 0) -/

theorem prI_sh (a b : ℕ) : prI (sh n) a b = prI n (a + 1) (b + 1) := by
  unfold prI
  rw [← Finset.prod_Ico_add' (fun u => n u + 1) a b 1]; rfl

theorem d_sh (k : ℕ) : d n (k + 1) = c (sh n) k := by
  induction k with
  | zero => simp [d, c, Pi, prI_self]
  | succ k ih =>
    rw [show d n (k + 1 + 1) = (n (k + 1) + 1) * d n (k + 1) + (-1) ^ (k + 1) from rfl, ih, c_succ]
    simp only [sh_apply, pow_succ]; ring

theorem Pi_sh (k : ℕ) : Pi n (k + 1) = (n 0 + 1) * Pi (sh n) k := by
  unfold Pi
  rw [prI_sh]
  unfold prI; rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]

theorem c_sh (k : ℕ) : c n (k + 1) = n 0 * Pi (sh n) k + d (sh n) k := by
  have h1 := Pi_sh n k
  have h2 := d_sh n k
  have h3 := Pi_cd (sh n) k
  simp only [c] at *
  rw [h1, h2]; linarith

/-- two steps of the shift -/
theorem c_sh2 (k : ℕ) : c n (k + 2) = n 0 * (n 1 + 1) * Pi (sh (sh n)) k + c (sh (sh n)) k := by
  rw [show k + 2 = k + 1 + 1 by ring, c_sh, Pi_sh, d_sh]; simp only [sh_apply]; ring

theorem d_sh2 (k : ℕ) : d n (k + 2) = n 1 * Pi (sh (sh n)) k + d (sh (sh n)) k := by
  rw [show k + 2 = k + 1 + 1 by ring, d_sh, c_sh]; simp only [sh_apply]

/-! ## Sums used by the last forms -/

theorem sumP_eq (L : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, j < L) :
    ∑ j ∈ s, n j * P n L (j + 1) = (n L + 1) * ∑ j ∈ s, n j * prI n (j + 1) L := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [P_eq n L (j + 1) (hs j hj)]; ring

theorem Ev_filter (b : ℕ) : ∑ j ∈ (range b).filter Even, n j * prI n (j + 1) b = Ev n b := by
  rw [sum_filter_eq_WSI]; rfl

theorem Od_filter (b : ℕ) : ∑ j ∈ (range b).filter Odd, n j * prI n (j + 1) b = Od n b := by
  rw [sum_filter_eq_WSI]; rfl

/-- a filtered sum with suffix products to b + 1, over range b -/
theorem filter_top (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ∑ j ∈ (range b).filter p, n j * prI n (j + 1) (b + 1) =
      (n b + 1) * ∑ j ∈ (range b).filter p, n j * prI n (j + 1) b := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [prI_succ n (j + 1) b (by simp at hj; omega)]; ring

/-- a filtered sum over Ico 2 (b + 2), as a weighted sum of the path without its first two tiers -/
theorem filter_sh2 (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ∑ j ∈ (Ico 2 (b + 2)).filter p, n j * prI n (j + 1) (b + 2) =
      WSI (sh (sh n)) (fun j => if p (j + 2) then n (j + 2) else 0) 0 b := by
  rw [Finset.sum_filter]
  have h := Finset.sum_Ico_add' (fun j => if p j then n j * prI n (j + 1) (b + 2) else 0) 0 b 2
  simp only [zero_add] at h
  rw [← h]; unfold WSI
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [prI_sh, prI_sh]
  by_cases hp : p (j + 2) <;> simp [hp]

theorem evenW_sh2 : (fun j => if Even (j + 2) then n (j + 2) else 0) = evenW (sh (sh n)) := by
  funext j; simp [evenW, Nat.even_add]

theorem oddW_sh2 : (fun j => if Odd (j + 2) then n (j + 2) else 0) = oddW (sh (sh n)) := by
  funext j; simp [oddW, Nat.odd_add]

theorem prI_sh2 (a b : ℕ) : prI (sh (sh n)) a b = prI n (a + 2) (b + 2) := by
  rw [prI_sh, prI_sh]

/-! ## Closed forms of the last forms in terms of c and d -/

section
variable (m : ℕ)

theorem ev2 : Even (2 * m) := ⟨m, by ring⟩
theorem ev22 : Even (2 * m + 2) := ⟨m + 1, by ring⟩
theorem od21 : Odd (2 * m + 1) := ⟨m, rfl⟩
theorem od23 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩

/-- odd T, L = 2m + 2: β_L = (n_L + 1) c_L + 2 n_L d_L - 1 -/
theorem betaLast_cd : betaLast n (2 * m + 2) =
    (n (2 * m + 2) + 1) * c n (2 * m + 2) + 2 * n (2 * m + 2) * d n (2 * m + 2) - 1 := by
  have h1 : (range (2 * m + 2)).filter Even = insert 0 ((Ico 2 (2 * m + 2 - 1)).filter Even) := by
    rw [← even_range_split (2 * m + 2) (by omega)]
    ext j; simp only [mem_filter, mem_range]
    constructor <;> rintro ⟨h, he⟩ <;> exact ⟨by have := Nat.even_iff.1 he; omega, he⟩
  have hE : n 0 * P n (2 * m + 2) 1 + ∑ j ∈ (Ico 2 (2 * m + 2 - 1)).filter Even, n j * P n (2 * m + 2) (j + 1) =
      (n (2 * m + 2) + 1) * Ev n (2 * m + 2) := by
    have h2 : ∑ j ∈ (range (2 * m + 2)).filter Even, n j * P n (2 * m + 2) (j + 1) =
        n 0 * P n (2 * m + 2) 1 + ∑ j ∈ (Ico 2 (2 * m + 2 - 1)).filter Even, n j * P n (2 * m + 2) (j + 1) := by
      rw [h1, Finset.sum_insert (by simp)]
    rw [← h2, sumP_eq n _ _ (fun j hj => by simp at hj; omega), Ev_filter]
  have hO : eL n (2 * m + 2) = Od n (2 * m + 2) := Od_filter n _
  unfold betaLast
  rw [show n 0 * P n (2 * m + 2) 1 + n (2 * m + 2) * (2 * eL n (2 * m + 2) + 1) +
      ∑ j ∈ (Ico 2 (2 * m + 2 - 1)).filter Even, n j * P n (2 * m + 2) (j + 1) =
      (n 0 * P n (2 * m + 2) 1 + ∑ j ∈ (Ico 2 (2 * m + 2 - 1)).filter Even, n j * P n (2 * m + 2) (j + 1)) +
        n (2 * m + 2) * (2 * eL n (2 * m + 2) + 1) by ring, hE, hO, c_EO, d_EO]
  simp [ev22 m, Nat.not_odd_iff_even.2 (ev22 m)]; ring

theorem deltaLast_cd : deltaLast n (2 * m + 2) = c n (2 * m + 2) - 1 := by
  unfold deltaLast gL
  rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, Ev_filter, c_EO,
    show 2 * m + 2 = 2 * m + 1 + 1 by ring, Ev_succ n (2 * m + 1)]
  simp [evenW, Nat.not_even_iff_odd.2 (od21 m), show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩]

/-- even T, L = 2m + 3, the main last form: with c' = c_{L-1}, d' = d_{L-1}, N = n_{L-1} -/
theorem betaMain_cd : betaMain n (2 * m + 3) =
    (c n (2 * m + 2) - 1) * (n (2 * m + 3) * (n (2 * m + 2) + 1) + 1) +
      n (2 * m + 3) * (2 * (n (2 * m + 2) + 1) * d n (2 * m + 2) + n (2 * m + 2) + 2) := by
  have hG : Ge n (2 * m + 3) = c n (2 * m + 2) - 1 := by
    unfold Ge
    rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega, show 2 * m + 3 - 1 = 2 * m + 1 + 1 by omega, filter_top,
      Ev_filter, c_EO, Ev_succ n (2 * m + 1)]
    simp [evenW, Nat.not_even_iff_odd.2 (od21 m), show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩]
  have he : e1 n (2 * m + 3) = (n (2 * m + 2) + 1) * d n (2 * m + 2) := by
    unfold e1
    rw [show 2 * m + 3 - 1 = 2 * m + 2 by omega, show 2 * m + 3 = 2 * m + 2 + 1 by omega, filter_top,
      Od_filter, d_EO]
    simp [Nat.not_odd_iff_even.2 (ev22 m)]
  unfold betaMain hh
  rw [hG, he, show 2 * m + 3 - 1 = 2 * m + 2 by omega]; ring

theorem deltaMain_cd : deltaMain n (2 * m + 3) =
    (2 * n (2 * m + 3) + 1) * c n (2 * m + 2) + 2 * n (2 * m + 3) * d n (2 * m + 2) - 1 := by
  have hg : g1 n (2 * m + 3) = c n (2 * m + 1) := by
    unfold g1
    rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega, Ev_filter, c_EO]
    simp [Nat.not_even_iff_odd.2 (od21 m)]
  have hf : f1 n (2 * m + 3) = d n (2 * m + 1) := by
    unfold f1
    rw [show 2 * m + 3 - 3 = 2 * m by omega, show 2 * m + 3 - 2 = 2 * m + 1 by omega, filter_top,
      Od_filter, d_EO, Od_succ]
    simp [oddW, Nat.not_odd_iff_even.2 (ev2 m), od21 m]; ring
  unfold deltaMain
  rw [hg, hf, show 2 * m + 3 - 2 = 2 * m + 1 by omega, c_od, d_od]; ring

/-- even T, L = 2m + 3, the additional last form, in c'' = c_{L-2}, d'' = d_{L-2} of the path without
its first two tiers (Q = c'' + d'' = pr(2, L - 1)) -/
theorem betaExtra_cd : betaExtra n (2 * m + 3) =
    n 0 * n 1 * (n (2 * m + 3) + 1) * (c (sh (sh n)) (2 * m + 1) + d (sh (sh n)) (2 * m + 1)) +
      n (2 * m + 3) * (2 * n 1 * (c (sh (sh n)) (2 * m + 1) + d (sh (sh n)) (2 * m + 1)) +
        2 * c (sh (sh n)) (2 * m + 1) + 1) +
      (n (2 * m + 3) + 1) * (d (sh (sh n)) (2 * m + 1) - 1) := by
  have hQ : prI n 2 (2 * m + 3) = c (sh (sh n)) (2 * m + 1) + d (sh (sh n)) (2 * m + 1) := by
    rw [← Pi_cd, Pi, prI_sh2]
  have hP2 : P n (2 * m + 3) 2 = prI n 2 (2 * m + 3) * (n (2 * m + 3) + 1) := P_eq n _ 2 (by omega)
  have he2 : e2 n (2 * m + 3) = n 1 * prI n 2 (2 * m + 3) + c (sh (sh n)) (2 * m + 1) := by
    unfold e2
    rw [show 2 * m + 3 = 2 * m + 1 + 2 by ring, filter_sh2, evenW_sh2, c_EO]
    simp [Nat.not_even_iff_odd.2 (od21 m)]; rfl
  have hset : (Ico 3 (2 * m + 3 - 1)).filter Odd = (Ico 2 (2 * m + 1 + 2)).filter Odd := by
    ext j; simp only [mem_filter, mem_Ico]
    constructor <;> rintro ⟨h, ho⟩ <;> exact ⟨by have := Nat.odd_iff.1 ho; omega, ho⟩
  have hS : ∑ j ∈ (Ico 3 (2 * m + 3 - 1)).filter Odd, n j * P n (2 * m + 3) (j + 1) =
      (n (2 * m + 3) + 1) * (d (sh (sh n)) (2 * m + 1) - 1) := by
    rw [hset, sumP_eq n _ _ (fun j hj => by simp at hj; omega), show 2 * m + 3 = 2 * m + 1 + 2 by ring,
      filter_sh2, oddW_sh2, d_EO]
    simp only [od21 m, ↓reduceIte]
    unfold Od; ring
  unfold betaExtra
  rw [hP2, he2, hS, hQ]; ring

theorem deltaExtra_cd : deltaExtra n (2 * m + 3) =
    n 0 * n 1 * (c (sh (sh n)) (2 * m + 1) + d (sh (sh n)) (2 * m + 1)) + d (sh (sh n)) (2 * m + 1) - 1 := by
  have hset : (Ico 3 (2 * m + 3 - 1)).filter Odd = (Ico 2 (2 * m + 2)).filter Odd := by
    ext j; simp only [mem_filter, mem_Ico]
    constructor <;> rintro ⟨h, ho⟩ <;> exact ⟨by have := Nat.odd_iff.1 ho; omega, ho⟩
  have hS : ∑ j ∈ (Ico 3 (2 * m + 3 - 1)).filter Odd, n j * prI n (j + 1) (2 * m + 3 - 1) =
      d (sh (sh n)) (2 * m) := by
    rw [hset, show 2 * m + 3 - 1 = 2 * m + 2 by omega, filter_sh2, oddW_sh2, d_EO]
    simp [Nat.not_odd_iff_even.2 (ev2 m)]; rfl
  have hQ : (n (2 * m + 2) + 1) * prI n 2 (2 * m + 2) =
      c (sh (sh n)) (2 * m + 1) + d (sh (sh n)) (2 * m + 1) := by
    rw [← Pi_cd, Pi, prI_sh2, prI_succ n 2 (2 * m + 2) (by omega)]; ring
  have hd := d_ev (sh (sh n)) m
  simp only [sh_apply] at hd
  unfold deltaExtra
  rw [hS, show 2 * m + 3 - 1 = 2 * m + 2 by omega]
  rw [show (n (2 * m + 2) + 1) * (n 0 * n 1 * prI n 2 (2 * m + 2) + d (sh (sh n)) (2 * m)) =
      n 0 * n 1 * ((n (2 * m + 2) + 1) * prI n 2 (2 * m + 2)) + (n (2 * m + 2) + 1) * d (sh (sh n)) (2 * m) by ring,
    hQ, hd]; ring

/-- the rule form of tier L - 1 (L = l + 1) -/
theorem beta_last_tier (l : ℕ) : beta n (l + 1) l =
    n l * (c n l * (n (l + 1) + 2) + 2 * d n l * (n (l + 1) + 1)) := by
  unfold beta M P
  rw [prI_self, show l + 1 + 1 = (l + 1) + 1 from rfl, prI_succ n (l + 1) (l + 1) le_rfl, prI_self]
  simp

theorem delta_last_tier (l : ℕ) : delta n (l + 1) l = 2 * n l * (c n l + d n l) := by
  unfold delta M; rw [prI_self, Pi_cd]; ring

end

end EL.H1
