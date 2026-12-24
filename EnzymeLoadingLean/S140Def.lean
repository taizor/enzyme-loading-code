/-
  Phase 41: Proposition S140 (open start, three-variable first letter), the definitions and the kernel checks.

  Reduction.  By Theorem S98 the word has no bounce, so it stays at level 2 from the cut after tier 0 on.  The right
  columns stay in the cone `CR2` of Phase 40 with D = (2 n₀ + 1) Π - 1, Π = Π_{1 ≤ u < s} (n_u + 1); the first letter is
  one more functional on that cone (|kp| ≤ 2 n₀ lead).  The size bound W + 1 ≥ n₀ M (3 n_L + 4) is weaker than `Dom`, so the two checks use
  their own domains:
    middle letters:  a + 2 = (2 n₀ + 1) Π, b = n_s,           W + 1 ≥ 2 (a + 2)(b + 1);
    last letters:    a = n₀, b = M, c = n_L,                 W + 1 ≥ a b (3 c + 4),  D = (2 a + 1) b - 1.
  The start (size a = n₀, D = 2 a) uses the second domain.
-/
import EnzymeLoadingLean.S98Check

namespace EL.S140
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.S98

/-- W = 2 (a + 2)(b + 1) - 1 + w -/
def iWm : Poly := scaleT 2 (mulF (cP 2 ++ iA) (cP 1 ++ iB)) ++ vw ++ cP (-1)
/-- W = a b (3 c + 4) - 1 + w -/
def iWe : Poly := mulF (mulF iA iB) (scaleT 3 iC ++ cP 4) ++ vw ++ cP (-1)

def imgOf (w : Poly) : Nat → List Poly
  | 0 => [iA, w]
  | 1 => [iB, w]
  | 2 => [iC, w]
  | _ => [iA, iB, iC, w]

def ptG (w : Poly) : Nat → Nat → Int := fun t j => evalZ (Xk SB wB) ((imgOf w t).getD j one)
def chkG (w : Poly) (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV (imgOf w) e v < SB)) &&
  decide (nA (imgOf w) e < 2 ^ (wB - 1)) && kronOK SB wB (evZ (ptG w) e)

def absLeG (w : Poly) (u v : KE) : Bool := chkG w (subE u v) && chkG w (.add u v)
def onR2G (w : Poly) (D : KE) (φ : Nat → KE) : Bool :=
  absLeG w (φ 10) (φ 11) && absLeG w (.mul D (φ 10)) (φ 12) && absLeG w (φ 14) (φ 13) && absLeG w (.mul D (φ 14)) (φ 15) &&
  absLeG w (φ 18) (φ 16) && absLeG w (φ 18) (φ 17)

/-- D = a + 1, D' = (b + 1)(a + 2) - 1 after a tier of size b, and D = (2 a + 1) b - 1 at the last cut -/
def Dm : KE := .fac 3 [(1, [1]), (1, [])]
def Dm' : KE := .fac 3 [(1, [1, 1]), (2, [0, 1]), (1, [1]), (1, [])]
def De : KE := .fac 3 [(2, [1, 1]), (1, [0, 1]), (-1, [])]
def Ds : KE := .fac 3 [(2, [1])]

def mid2W (M : Ent) : Bool := blkZ 2 2 M || (R2 Dm).all (fun ψ => onR2G iWm Dm' (pullR 1 M ψ))
def last2W (M : Ent) : Bool := (R2 De).all (fun ψ => chkG iWe (pullR 2 M ψ 19))
/-- the first letter from level 0 to level 2 is ≥ 0 on the cone with D = 2 a -/
def start2W (M : Ent) : Bool := blkZ 0 2 M || onR2G iWe Ds (fun y => .fac 0 (entryP M 0 y))

end EL.S140
