/-
  Phase 40: Theorem S98 (the bounce class), the definitions and the kernel checks.

  Reduction.  The supplement splits a word at a bounce (S94), factors the bounces out by an induction on their number
  (S95) and proves two one-sided conditions (F_L) (S96), (F_R) (S97) for prefixes / suffixes without a bounce.  Here
  the induction runs over the cuts, with one polyhedral cone per level on each side, and *every* stored letter keeps
  the cones, bounces included; no fresh case, no generators and no level-2 projection are needed.
    left row l,   level 1:  |y₁| + |y₂| ≤ D f,  |c| + |D₂| ≤ D₁,  |p| + |Q₁| ≤ Q₂        (D = 2 Π - 1)
                  level 2:  |KU.pt| ≤ KU.kt,  |PU.kt| ≤ PU.pt                              (B_L)
    right col r,  level 1:  |K.p| ≤ K.k,  |P.k| ≤ P.p                                      (B_R)
                  level 2:  |pt| + D |kp| ≤ kt (KU),  |kt| + D |kp| ≤ pt (PU),  |kt| + |pt| ≤ kp (KP).
  A linear functional ψ of a target cone pulled back through a letter is a functional φ on the source cone, and it is
  ≥ 0 there when finitely many combinations of its coefficients are ≥ 0: these are polynomials in the sizes, checked
  by Kronecker positivity on Dom.
-/
import EnzymeLoadingLean.S139DeadData
import EnzymeLoadingLean.Words

namespace EL.S98
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139

/-- a functional: (state, coefficient) -/
abbrev Fnl := List (Nat × KE)

def one' : KE := cE 1
def mone : KE := cE (-1)
def sgs : List KE := [one', mone]

/-- α m + β u + γ v over the four signs of (β, γ) -/
def tri (m u v : Nat) (α β γ : KE) : List Fnl :=
  sgs.flatMap (fun s => sgs.map (fun t => [(m, α), (u, .mul s β), (v, .mul t γ)]))
def duo (m u : Nat) : List Fnl := sgs.map (fun s => [(m, one'), (u, s)])

/-- the functionals of the four cones -/
def L1 (D : KE) : List Fnl := tri 1 2 3 D one' one' ++ tri 5 6 4 one' one' one' ++ tri 9 8 7 one' one' one'
def L2 : List Fnl := duo 10 11 ++ duo 14 13
def R1 : List Fnl := duo 5 6 ++ duo 9 8
def R2 (D : KE) : List Fnl := tri 10 11 12 one' one' D ++ tri 14 13 15 one' one' D ++ tri 18 16 17 one' one' one'

/-! ### positivity on Dom with a small Kronecker box (the degrees here are low) -/

def SB : Nat := 5
def wB : Nat := 32
def ptB : Nat → Nat → Int := fun t j => evalZ (Xk SB wB) ((img t).getD j one)
def chkB (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV img e v < SB)) &&
  decide (nA img e < 2 ^ (wB - 1)) && kronOK SB wB (evZ ptB e)
def zeroB (e : KE) : Bool := chkB e && chkB (negE e)

/-- |v| ≤ u -/
def absLe (u v : KE) : Bool := chkB (subE u v) && chkB (.add u v)

/-- a functional φ is ≥ 0 on a cone -/
def onL1 (D : KE) (φ : Nat → KE) : Bool :=
  absLe (φ 1) (.mul D (φ 2)) && absLe (φ 1) (.mul D (φ 3)) && absLe (φ 5) (φ 6) && absLe (φ 5) (φ 4) &&
  absLe (φ 9) (φ 8) && absLe (φ 9) (φ 7)
def onL2 (φ : Nat → KE) : Bool :=
  absLe (φ 10) (φ 11) && absLe (φ 14) (φ 13) && [12, 15, 16, 17, 18].all (fun x => zeroB (φ x))
def onR1 (φ : Nat → KE) : Bool :=
  absLe (φ 5) (φ 6) && absLe (φ 9) (φ 8) && [1, 2, 3, 4, 7].all (fun x => zeroB (φ x))
def onR2 (D : KE) (φ : Nat → KE) : Bool :=
  absLe (φ 10) (φ 11) && absLe (.mul D (φ 10)) (φ 12) && absLe (φ 14) (φ 13) && absLe (.mul D (φ 14)) (φ 15) &&
  absLe (φ 18) (φ 16) && absLe (φ 18) (φ 17)

/-- pull back a functional through a letter: from the target (rows) and from the source (columns) -/
def pullL (k : Nat) (M : Ent) (ψ : Fnl) (x : Nat) : KE :=
  ψ.foldr (fun q acc => .add (.mul q.2 (.fac k (entryP M x q.1))) acc) (cE 0)
def pullR (k : Nat) (M : Ent) (ψ : Fnl) (y : Nat) : KE :=
  ψ.foldr (fun q acc => .add (.mul q.2 (.fac k (entryP M q.1 y))) acc) (cE 0)

/-- D = 2 Π - 1 with Π = a + 1, and D' = 2 (b + 1) Π - 1 after a tier of size b -/
def Da : KE := .fac 3 [(2, [1]), (1, [])]
def Dab : KE := .fac 3 [(2, [1, 1]), (2, [0, 1]), (2, [1]), (1, [])]
def Db : KE := .fac 3 [(2, [0, 1]), (1, [])]

/-- no entry from level p to level q -/
def blkZ (p q : Nat) (M : Ent) : Bool := M.all (fun e => !(EL.Words.levN e.1 == p && EL.Words.levN e.2.1 == q))

/-- the blocks of a middle letter (tier size b, Π = a + 1): both sides -/
def ok11 (M : Ent) : Bool := blkZ 1 1 M ||
  ((L1 Dab).all (fun ψ => onL1 Da (pullL 1 M ψ)) && R1.all (fun ψ => onR1 (pullR 1 M ψ)))
def ok12 (M : Ent) : Bool := blkZ 1 2 M ||
  (L2.all (fun ψ => onL1 Da (pullL 1 M ψ)) && R1.all (fun ψ => onR2 Db (pullR 1 M ψ)))
def ok22 (M : Ent) : Bool := blkZ 2 2 M ||
  (L2.all (fun ψ => onL2 (pullL 1 M ψ)) && (R2 Da).all (fun ψ => onR2 Dab (pullR 1 M ψ)))
/-- a bounce lands on the block -/
def ok21 (M : Ent) : Bool := blkZ 2 1 M ||
  ((L1 Dab).all (fun ψ => onL2 (pullL 1 M ψ)) && (R2 Da).all (fun ψ => onR1 (pullR 1 M ψ)) &&
    [10, 11, 12, 13, 14, 15, 16, 17, 18].all (fun x => [1, 2, 3, 4, 7].all (fun y => zeroB (.fac 1 (entryP M x y)))))
def midOK (M : Ent) : Bool := ok11 M && ok12 M && ok22 M && ok21 M
/-- a start (row st, size a) and a last letter (size c) -/
def startOK' (st : Nat) (M : Ent) : Bool :=
  (L1 Da).all (fun ψ => chkB (pullL 0 M ψ st)) && L2.all (fun ψ => chkB (pullL 0 M ψ st))
def lastOK (M : Ent) : Bool :=
  R1.all (fun ψ => chkB (pullR 2 M ψ 19)) && (R2 Da).all (fun ψ => chkB (pullR 2 M ψ 19))

end EL.S98
