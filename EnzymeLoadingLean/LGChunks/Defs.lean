/-
  Phase 07 (B5, A4, A5): what is checked per local monomial (one kernel theorem each, LGChunks/F, M0, M1, L):
  * `checkMon`: the vertex letters agree with the hinted stored letters (0 = zero letter, k + 1 = stored letter k);
  * `affOK`: the symbolic letter has degree ≤ 1 in every position block, κ included (BLOCK-AFFINITY);
  * `transOK` (last tier): translating the last-tier positions by t changes no entry (TRANSLATION-INVARIANCE).
-/
import EnzymeLoadingLean.LetterGen
import EnzymeLoadingLean.LetterGenData
import EnzymeLoadingLean.ConeCert

namespace EL.LGen
open EL EL.S88 EL.Deriv EL.Cone

def cntOf (t : Nat) : Nat := match t with | 0 => 79 | 1 => 728 | _ => 271

def hintsOf (t : Nat) : List (List Nat) := match t with | 0 => LGenData.hints0 | 1 => LGenData.hints1 | _ => LGenData.hints2

def pairs (t : Nat) : List (List (Nat × Nat) × List Nat) := (monomials t).zip (hintsOf t)

/-- one monomial: the vertex letters agree with the hinted stored letters -/
def checkMon (t : Nat) (q : List (Nat × Nat) × List Nat) : Bool :=
  let Vs := vertexLetters t q.1
  Vs.length == q.2.length &&
    (Vs.zip q.2).all (fun r => if r.2 == 0 then r.1.isEmpty else (r.2 ≤ cntOf t && letEq r.1 (letterOf t (r.2 - 1))))

/-- the total degree of a packed monomial in a block of variables -/
def degIn (g : List Nat) (e : Nat) : Nat := g.foldr (fun v a => dig e v + a) 0

/-- degree ≤ 1 in every position block (κ included) -/
def affOK (t : Nat) (vl : List (Nat × Nat)) : Bool :=
  (groups t vl).all (fun g => (symLetter t vl).all (fun e => e.2.2.all (fun tm => degIn g tm.2 ≤ 1)))

/-- the last-tier letter with all positions translated by t = (variable 12, variable 13) is the same letter -/
def transOK (vl : List (Nat × Nat)) : Bool := symLetter 2 vl true == symLetter 2 vl

def fullOK (t : Nat) (q : List (Nat × Nat) × List Nat) : Bool :=
  checkMon t q && affOK t q.1 && (t != 2 || transOK q.1)

theorem lens : (monomials 0).length = 153 ∧ (hintsOf 0).length = 153 ∧ (monomials 1).length = 145 ∧
    (hintsOf 1).length = 145 ∧ (monomials 2).length = 100 ∧ (hintsOf 2).length = 100 := by decide +kernel

/-- every stored letter index occurs in a hint -/
theorem hints_cover : ∀ t < 3, (List.range (cntOf t)).all (fun i => (hintsOf t).any (fun h => h.contains (i + 1))) = true := by
  decide +kernel

end EL.LGen
