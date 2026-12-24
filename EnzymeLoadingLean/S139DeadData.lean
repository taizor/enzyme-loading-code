/-
  Phase 38: the per-pair data of the dead special pairs of Proposition S139 (kernel checks).

  For every start and special last generator (175, 181: measured row PU; 247, 255: measured row KU) one record
  `DPair` says the form of the dead value: the measured row is zero (`triv`), or the sign of its second component,
  the shift flag (the other lead may be zero) and the start ratio used by the chain invariant (`ym`: none = the KP row
  of the start is nonzero, so the start ratio of Step 1 is used; some (ε₁, ε₂) = the explicit ratio (ε₁ n₀, ε₂ n₀) in
  the hexagon of the body F₀).  `deadOK` checks with Kronecker positivity on Dom(n₀, 1, c, W): the lead > 0, the sign
  of the second component, the other lead > 0 when there is no shift, the cores `coreP`, `brP` of Phase 36/37, the
  column of the last generator (q_kp = ±(c + 1), the other U row has q = 0) and the start ratio.
-/
import EnzymeLoadingLean.S139DeadVal

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-! ### Kronecker trees of the cores -/

def cE (k : Int) : KE := .fac 3 (cP k)
def xE : KE := .fac 3 xP
def zE : KE := .fac 3 zP
def c1E : KE := .fac 3 (yc ++ cP 1)
def aE : KE := .fac 3 ya
def subE (p q : KE) : KE := .add p (negE q)

def brE (L k : KE) (θ sh : Int) : KE :=
  subE (.mul aE (subE (.mul (.add L k) zE) (.mul (cE θ) (.mul k xE)))) (.mul (cE sh) (.mul xE k))
def coreE (V L k : KE) (G θ sh : Int) : KE :=
  .add (subE (.mul xE V) (.mul c1E (.mul (.add L k) (.mul zE zE)))) (.mul c1E (.mul (cE G) (brE L k θ sh)))

/-- e = 0 by two checks -/
def zeroC (e : KE) : Bool := chkA e && chkA (negE e)

structure DPair where
  i : Nat
  k : Nat
  ku : Bool
  triv : Bool
  neg : Bool
  sh : Int
  ym : Option (Int × Int)

def deadOK (p : DPair) : Bool :=
  let L := if p.ku then fT p.i 10 else fT p.i 14
  let s := if p.ku then fT p.i 11 else fT p.i 13
  let O := if p.ku then fT p.i 14 else fT p.i 10
  let kp := if p.ku then fT p.i 12 else fT p.i 15
  let qkp := if p.ku then gT p.k 12 else gT p.k 15
  let V := if p.ku then .add (.mul (gT p.k 10) L) (.mul (gT p.k 11) s) else .add (.mul (gT p.k 13) s) (.mul (gT p.k 14) L)
  let other := if p.ku then [13, 14, 15] else [10, 11, 12]
  let kk := if p.neg then negE s else s
  other.all (fun x => zeroC (gT p.k x)) &&
  (if p.ku then zeroC (.add qkp c1E) else zeroC (subE qkp c1E)) &&
  (if p.triv then zeroC L && zeroC s && zeroC kp else
    posA L && chkA kk && (p.sh == 0 || p.sh == 1) && (p.sh == 1 || posA O) &&
    (if p.neg then chkA (brE L kk 0 p.sh) && chkA (coreE V L kk 2 0 p.sh)
     else chkA (brE L kk 1 p.sh) && chkA (coreE V L kk 4 1 p.sh) && chkA (coreE V L kk 2 0 p.sh)) &&
    (match p.ym with
     | none => posA (fT p.i 18)
     | some (e1, e2) => decide (-1 ≤ e1 ∧ e1 ≤ 1 ∧ -1 ≤ e2 ∧ e2 ≤ 1 ∧ -1 ≤ e1 + e2 ∧ e1 + e2 ≤ 1) &&
        (if p.ku then zeroC (subE kp (.add (.mul (cE e1) (.mul aE s)) (negE (.mul (cE e2) (.mul aE L)))))
         else zeroC (subE kp (.add (.mul (cE e1) (.mul aE L)) (negE (.mul (cE e2) (.mul aE s))))))))

/-- the 92 pairs (23 starts × the special last generators 175, 181, 247, 255) -/
def deadPairs : List DPair := [
  ⟨13, 175, false, false, false, 1, none⟩, ⟨14, 175, false, false, false, 1, none⟩, ⟨15, 175, false, false, false, 1, some (-1, 1)⟩,
  ⟨16, 175, false, false, false, 1, some (1, 0)⟩, ⟨17, 175, false, false, false, 0, none⟩, ⟨18, 175, false, false, false, 0, none⟩,
  ⟨19, 175, false, false, false, 1, some (0, 0)⟩, ⟨20, 175, false, false, false, 1, some (-1, 1)⟩, ⟨21, 175, false, false, true, 0, none⟩,
  ⟨22, 175, false, false, true, 0, none⟩, ⟨23, 175, false, false, true, 1, some (0, 0)⟩, ⟨24, 175, false, false, true, 1, some (1, -1)⟩,
  ⟨27, 175, false, false, true, 0, none⟩, ⟨28, 175, false, false, true, 0, none⟩, ⟨40, 175, false, true, false, 0, none⟩,
  ⟨41, 175, false, true, false, 0, none⟩, ⟨42, 175, false, true, false, 0, none⟩, ⟨43, 175, false, true, false, 0, none⟩,
  ⟨46, 175, false, true, false, 0, none⟩, ⟨47, 175, false, true, false, 0, none⟩, ⟨48, 175, false, true, false, 0, none⟩,
  ⟨49, 175, false, true, false, 0, none⟩, ⟨61, 175, false, true, false, 0, none⟩, ⟨13, 181, false, false, false, 1, none⟩,
  ⟨14, 181, false, false, false, 1, none⟩, ⟨15, 181, false, false, false, 1, some (-1, 1)⟩, ⟨16, 181, false, false, false, 1, some (1, 0)⟩,
  ⟨17, 181, false, false, false, 0, none⟩, ⟨18, 181, false, false, false, 0, none⟩, ⟨19, 181, false, false, false, 1, some (0, 0)⟩,
  ⟨20, 181, false, false, false, 1, some (-1, 1)⟩, ⟨21, 181, false, false, true, 0, none⟩, ⟨22, 181, false, false, true, 0, none⟩,
  ⟨23, 181, false, false, true, 1, some (0, 0)⟩, ⟨24, 181, false, false, true, 1, some (1, -1)⟩, ⟨27, 181, false, false, true, 0, none⟩,
  ⟨28, 181, false, false, true, 0, none⟩, ⟨40, 181, false, true, false, 0, none⟩, ⟨41, 181, false, true, false, 0, none⟩,
  ⟨42, 181, false, true, false, 0, none⟩, ⟨43, 181, false, true, false, 0, none⟩, ⟨46, 181, false, true, false, 0, none⟩,
  ⟨47, 181, false, true, false, 0, none⟩, ⟨48, 181, false, true, false, 0, none⟩, ⟨49, 181, false, true, false, 0, none⟩,
  ⟨61, 181, false, true, false, 0, none⟩, ⟨13, 247, true, true, false, 0, none⟩, ⟨14, 247, true, true, false, 0, none⟩,
  ⟨15, 247, true, true, false, 0, none⟩, ⟨16, 247, true, true, false, 0, none⟩, ⟨17, 247, true, false, false, 0, none⟩,
  ⟨18, 247, true, false, false, 0, none⟩, ⟨19, 247, true, true, false, 0, none⟩, ⟨20, 247, true, true, false, 0, none⟩,
  ⟨21, 247, true, false, true, 0, none⟩, ⟨22, 247, true, false, true, 0, none⟩, ⟨23, 247, true, true, false, 0, none⟩,
  ⟨24, 247, true, true, false, 0, none⟩, ⟨27, 247, true, false, true, 0, none⟩, ⟨28, 247, true, false, true, 0, none⟩,
  ⟨40, 247, true, false, true, 1, some (0, 0)⟩, ⟨41, 247, true, false, true, 1, some (-1, 1)⟩, ⟨42, 247, true, false, false, 1, some (0, 0)⟩,
  ⟨43, 247, true, false, false, 1, some (1, -1)⟩, ⟨46, 247, true, false, false, 1, none⟩, ⟨47, 247, true, false, false, 1, none⟩,
  ⟨48, 247, true, false, false, 1, some (0, 1)⟩, ⟨49, 247, true, false, false, 1, some (1, -1)⟩, ⟨61, 247, true, true, false, 0, none⟩,
  ⟨13, 255, true, true, false, 0, none⟩, ⟨14, 255, true, true, false, 0, none⟩, ⟨15, 255, true, true, false, 0, none⟩,
  ⟨16, 255, true, true, false, 0, none⟩, ⟨17, 255, true, false, false, 0, none⟩, ⟨18, 255, true, false, false, 0, none⟩,
  ⟨19, 255, true, true, false, 0, none⟩, ⟨20, 255, true, true, false, 0, none⟩, ⟨21, 255, true, false, true, 0, none⟩,
  ⟨22, 255, true, false, true, 0, none⟩, ⟨23, 255, true, true, false, 0, none⟩, ⟨24, 255, true, true, false, 0, none⟩,
  ⟨27, 255, true, false, true, 0, none⟩, ⟨28, 255, true, false, true, 0, none⟩, ⟨40, 255, true, false, true, 1, some (0, 0)⟩,
  ⟨41, 255, true, false, true, 1, some (-1, 1)⟩, ⟨42, 255, true, false, false, 1, some (0, 0)⟩, ⟨43, 255, true, false, false, 1, some (1, -1)⟩,
  ⟨46, 255, true, false, false, 1, none⟩, ⟨47, 255, true, false, false, 1, none⟩, ⟨48, 255, true, false, false, 1, some (0, 1)⟩,
  ⟨49, 255, true, false, false, 1, some (1, -1)⟩, ⟨61, 255, true, true, false, 0, none⟩]

set_option maxRecDepth 100000 in
theorem dead_all : deadPairs.all deadOK = true := by decide +kernel

/-- every start and special last generator has its record -/
theorem dead_cover : EL.S139D.starts.all (fun i => [175, 181, 247, 255].all (fun k =>
    deadPairs.any (fun p => p.i == i && p.k == k))) = true := by decide +kernel

end EL.S139
