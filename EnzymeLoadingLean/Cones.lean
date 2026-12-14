/-
  Phase 05 (B2): the reduction to the 8 rays.  The plane is the union of the 8 closed cones between consecutive rays
  among the axes and the diagonals; a function that is linear on each cone (`ConeLin`) is determined by its values on
  the 8 rays, so an inequality between two such functions holds everywhere iff it holds on the 8 rays (`ray_reduce`).
  The building blocks of Lemma S64 and of the sided bounds are cone-linear: ⟨v, ·⟩, M(u) = max |u_j|,
  m(u) = min u_j, c1t n u = max_j (n u_j + max(u_j, 0)) = max_j (n + [u_j > 0]) u_j.
-/
import Mathlib
import EnzymeLoadingLean.SupportFn

namespace EL.Cones
open EL.Support

/-- the 8 rays in counter-clockwise order: (1,0), (1,1), (0,1), (-1,1), (-1,0), (-1,-1), (0,-1), (1,-1) -/
def rayZ : Fin 8 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (-1, 1)
  | 4 => (-1, 0) | 5 => (-1, -1) | 6 => (0, -1) | 7 => (1, -1)

def ray (i : Fin 8) : Row := (((rayZ i).1 : ℝ), ((rayZ i).2 : ℝ))

/-- the point α r_k + β r_{k+1} of the cone k -/
def comb (k : Fin 8) (α β : ℝ) : Row := (α * (ray k).1 + β * (ray (k + 1)).1, α * (ray k).2 + β * (ray (k + 1)).2)

/-- **cone decomposition**: every direction is a nonnegative combination of two consecutive rays -/
theorem cone_decomp (u : Row) : ∃ k : Fin 8, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ u = comb k α β := by
  obtain ⟨x, y⟩ := u
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rcases le_total y x with h | h
    · exact ⟨0, x - y, y, by linarith, hy, by simp [comb, ray, rayZ]⟩
    · exact ⟨1, x, y - x, hx, by linarith, by simp [comb, ray, rayZ]⟩
  · rcases le_total x (-y) with h | h
    · exact ⟨6, -y - x, x, by linarith, hx, by simp [comb, ray, rayZ] <;> first | ring | (constructor <;> ring)⟩
    · exact ⟨7, -y, x + y, by linarith, by linarith, by simp [comb, ray, rayZ] <;> first | ring | (constructor <;> ring)⟩
  · rcases le_total (-x) y with h | h
    · exact ⟨2, y + x, -x, by linarith, by linarith, by simp [comb, ray, rayZ] <;> first | ring | (constructor <;> ring)⟩
    · exact ⟨3, y, -x - y, hy, by linarith, by simp [comb, ray, rayZ] <;> first | ring | (constructor <;> ring)⟩
  · rcases le_total x y with h | h
    · exact ⟨4, y - x, -y, by linarith, by linarith, by simp [comb, ray, rayZ] <;> first | ring | (constructor <;> ring)⟩
    · exact ⟨5, -x, x - y, by linarith, by linarith, by simp [comb, ray, rayZ] <;> first | ring | (constructor <;> ring)⟩

/-- linear on each of the 8 cones -/
def ConeLin (f : Row → ℝ) : Prop :=
  ∀ k : Fin 8, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → f (comb k α β) = α * f (ray k) + β * f (ray (k + 1))

/-- **reduction to the 8 rays** -/
theorem ray_reduce (F G : Row → ℝ) (hF : ConeLin F) (hG : ConeLin G) (h : ∀ i, F (ray i) ≤ G (ray i)) (u : Row) :
    F u ≤ G u := by
  obtain ⟨k, α, β, ha, hb, rfl⟩ := cone_decomp u
  rw [hF k α β ha hb, hG k α β ha hb]
  have h1 := mul_le_mul_of_nonneg_left (h k) ha
  have h2 := mul_le_mul_of_nonneg_left (h (k + 1)) hb
  linarith

theorem ConeLin.add {f g : Row → ℝ} (hf : ConeLin f) (hg : ConeLin g) : ConeLin (fun u => f u + g u) := by
  intro k α β ha hb; simp only [hf k α β ha hb, hg k α β ha hb]; ring

theorem ConeLin.sub {f g : Row → ℝ} (hf : ConeLin f) (hg : ConeLin g) : ConeLin (fun u => f u - g u) := by
  intro k α β ha hb; simp only [hf k α β ha hb, hg k α β ha hb]; ring

theorem ConeLin.smul {f : Row → ℝ} (c : ℝ) (hf : ConeLin f) : ConeLin (fun u => c * f u) := by
  intro k α β ha hb; simp only [hf k α β ha hb]; ring

theorem ConeLin.const_zero : ConeLin (fun _ => 0) := by intro k α β _ _; ring

theorem ray_neg (k : Fin 8) : ray (k + 4) = -ray k := by
  fin_cases k <;> simp [ray, rayZ] <;> norm_num

theorem comb_neg (k : Fin 8) (α β : ℝ) : -comb k α β = comb (k + 4) α β := by
  fin_cases k <;> simp [comb, ray, rayZ] <;> norm_num <;> first | ring | (constructor <;> ring)

/-- composition with u ↦ -u -/
theorem ConeLin.comp_neg {f : Row → ℝ} (hf : ConeLin f) : ConeLin (fun u => f (-u)) := by
  intro k α β ha hb
  have e1 : ray (k + 4 + 1) = -ray (k + 1) := by rw [show k + 4 + 1 = k + 1 + 4 by abel, ray_neg]
  show f (-comb k α β) = α * f (-ray k) + β * f (-ray (k + 1))
  rw [comb_neg, hf (k + 4) α β ha hb, ray_neg, e1]

theorem ip_coneLin (v : Row) : ConeLin (fun u => ip v u) := by
  intro k α β _ _; simp only [ip, comb]; ring

/-- M(u) = max(|u₁|, |u₂|) -/
noncomputable def Mx (u : Row) : ℝ := max |u.1| |u.2|
/-- m(u) = min(u₁, u₂) -/
noncomputable def mn (u : Row) : ℝ := min u.1 u.2
/-- c1t n u = max_j (n u_j + max(u_j, 0)) = max_j (n + [u_j > 0]) u_j -/
noncomputable def c1t (n : ℝ) (u : Row) : ℝ := max (n * u.1 + max u.1 0) (n * u.2 + max u.2 0)

theorem Mx_neg (u : Row) : Mx (-u) = Mx u := by simp [Mx]

theorem mn_le_Mx (u : Row) : mn u ≤ Mx u := by
  unfold mn Mx; exact le_trans (min_le_left _ _) (le_trans (le_abs_self _) (le_max_left _ _))

theorem Mx_nonneg (u : Row) : 0 ≤ Mx u := le_trans (abs_nonneg _) (le_max_left _ _)

theorem Mx_coneLin : ConeLin Mx := by
  intro k α β ha hb
  fin_cases k <;> simp only [comb, ray, rayZ, Mx] <;> norm_num <;> simp only [abs_eq_max_neg, max_def] <;>
    split_ifs <;> ring_nf at * <;> linarith

theorem mn_coneLin : ConeLin mn := by
  intro k α β ha hb
  fin_cases k <;> simp only [comb, ray, rayZ, mn] <;> norm_num <;> (try simp only [min_def]) <;> (try split_ifs) <;>
    ring_nf at * <;> linarith

theorem c1t_coneLin (n : ℝ) (hn : 1 ≤ n) : ConeLin (c1t n) := by
  intro k α β ha hb
  have h1 := mul_nonneg (by linarith : (0:ℝ) ≤ n) ha; have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ n) hb
  fin_cases k <;> simp only [comb, ray, rayZ, c1t] <;> norm_num <;> simp only [max_def] <;> split_ifs <;>
    ring_nf at * <;> linarith

end EL.Cones
