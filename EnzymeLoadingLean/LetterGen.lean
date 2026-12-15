/-
  Phase 07 (B): an independent generator of the local tier letters of the 20-state exterior transfer, from the
  column templates (notes/POSITION_HULL_LEMMA.md, lib/letters.py of v2.31 re-implemented, nothing imported):

  * local bases: laws Up < U < K < P and rows Pp < Pt < zK < zP, coordinates 0..3, a set of coordinates = a 4-bit mask;
  * kinds 0 X, 1 C0, 2 C1, 3 FC, 4 uK, 5 uP, 6 uT; first tier [X, C0, FC, uK, uP, uT], middle [X, C0, C1, FC, uT],
    last [X, C0, C1, FC]; routes: first [K], middle and last [Up, K];
  * column templates (B1): form row Pt + Σ_r (y_r - κ_r)(z_r - zP) (last tier: Pt - Pp + Σ_r y_r (z_r - zP)), a
    complex has its own column (law U + L_r, row form row + z_r) and a carrier column (law L_r, row z_r, factor W);
  * local monomials (B2): multisets of at most 4 columns (X, u kinds at most once; a complex variable of power 2 uses
    both of its columns; at most one doubled variable per complex kind);
  * letters (B3): sum over the column choices of the wedge of the law and row columns, started at the incoming state,
    with the contraction of Up, Pp on the middle and last tiers; the wedge sign is (-1)^#{keys above}, the same as
    `EL.Transfer.wedgeSign` (`sgn_eq_wedgeSign`);
  * positions are symbolic (variable 0 = n, 1 = W, 2 + 2i + j = y_{i,j}, 10 + j = κ_j); a vertex letter substitutes the
    corners of n·Δ₁ into the position blocks that occur.
  Nothing here reads the stored letter database; LetterGenCheck compares the generated letters with it.
-/
import EnzymeLoadingLean.Derivation

namespace EL.LGen
open EL EL.S88 EL.Deriv

/-! ### packed polynomials (kernel-friendly; converted to `Poly` only for the comparison)

A monomial is packed as Σ_v e_v 16^v (all exponents are < 16 here: at most 4 columns per letter, so every exponent
is ≤ 4, and ≤ 12 for n after the substitution). -/

abbrev KPoly := List (Int × Nat)

def kmerge : KPoly → KPoly → KPoly
  | [], q => q
  | t :: p, q => kmergeIn t p (kmerge p) q
where
  kmergeIn (t : Int × Nat) (p : KPoly) (rec : KPoly → KPoly) : KPoly → KPoly
    | [] => t :: p
    | s :: q =>
      if t.2 == s.2 then (if t.1 + s.1 == 0 then rec q else (t.1 + s.1, s.2) :: rec q)
      else if Nat.blt t.2 s.2 then t :: rec (s :: q)
      else s :: kmergeIn t p rec q

def kmul (p q : KPoly) : KPoly := p.foldr (fun t acc => kmerge (q.map (fun s => (t.1 * s.1, t.2 + s.2))) acc) []

def one : KPoly := [(1, 0)]
def vP (k : Nat) : KPoly := [(1, 16 ^ k)]
def scal (c : Int) (p : KPoly) : KPoly := if c = 0 then [] else p.map (fun t => (c * t.1, t.2))
def padd (p q : KPoly) : KPoly := kmerge p q
def kneg (p : KPoly) : KPoly := p.map (fun t => (-t.1, t.2))
def dig (k v : Nat) : Nat := k / 16 ^ v % 16

/-- back to `Poly` in (n, W) (variables 0, 1); a monomial with another variable becomes the poison monomial x₂ -/
def unpack (p : KPoly) : Poly :=
  p.map (fun t => (t.1, if t.2 < 256 then trimZeros [t.2 % 16, t.2 / 16] else [0, 0, 1]))

/-! ### kinds, monomials (B2) -/

def kindsOf : Nat → List Nat
  | 0 => [0, 1, 3, 4, 5, 6]
  | 1 => [0, 1, 2, 3, 6]
  | _ => [0, 1, 2, 3]

/-- X and the free parts occur at most once -/
def uniqK (k : Nat) : Bool := k == 0 || 4 ≤ k

/-- combinations with replacement (in the order of itertools: j copies of the first kind, j descending) -/
def cwr : List Nat → Nat → List (List Nat)
  | [], s => if s = 0 then [[]] else []
  | a :: as, s => ((List.range (s + 1)).reverse).flatMap (fun j => (cwr as (s - j)).map (List.replicate j a ++ ·))

/-- cartesian product (first factor slowest) -/
def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap (fun a => (prodL ls).map (a :: ·))

def cpxOf (typ : Nat) : List Nat := (kindsOf typ).filter (fun k => !uniqK k)

def validMs (ms : List Nat) : Bool := ms.all (fun k => !uniqK k || ms.count k ≤ 1)

/-- the variable list of a multiset with the doubled complex kinds `dbl` -/
def mkVl (typ : Nat) (ms : List Nat) (dbl : List Bool) : List (Nat × Nat) :=
  (kindsOf typ).flatMap (fun k =>
    let c := ms.count k
    if c = 0 then []
    else if (((cpxOf typ).zip dbl).lookup k).getD false then (k, 2) :: List.replicate (c - 2) (k, 1)
    else List.replicate c (k, 1))

/-- the local monomials of a tier type (at most 4 columns) -/
def monomials (typ : Nat) : List (List (Nat × Nat)) :=
  (List.range 5).flatMap (fun size =>
    ((cwr (kindsOf typ) size).filter validMs).flatMap (fun ms =>
      (prodL ((cpxOf typ).map (fun k => if 2 ≤ ms.count k then [false, true] else [false]))).map (mkVl typ ms)))

/-! ### column templates (B1) -/

structure Col where
  law : List (Nat × Int)
  row : List (Nat × KPoly)
  fac : Nat

def yv (i j : Nat) : Nat := 2 + 2 * i + j
def kv (j : Nat) : Nat := 10 + j

/-- y_{i,r} - κ_r (last tier: y_{i,r}); with `sh`, the last-tier positions are translated by t_r = variable 12 + r -/
def dd (typ i r : Nat) (sh : Bool := false) : KPoly :=
  if typ = 2 then (if sh then padd (vP (yv i r)) (vP (12 + r)) else vP (yv i r)) else padd (vP (yv i r)) (kneg (vP (kv r)))

/-- the row of a form at position y_i (duplicate coordinates are summed by the wedge) -/
def formRow (typ i : Nat) (sh : Bool := false) : List (Nat × KPoly) :=
  match typ with
  | 0 => [(1, one), (2, dd 0 i 0), (3, kneg (dd 0 i 0))]
  | 1 => [(1, one), (0, dd 1 i 0), (2, dd 1 i 1), (3, padd (kneg (dd 1 i 0)) (kneg (dd 1 i 1)))]
  | _ => [(1, one), (0, [(-1, 0)]), (0, dd 2 i 0 sh), (2, dd 2 i 1 sh),
      (3, padd (kneg (dd 2 i 0 sh)) (kneg (dd 2 i 1 sh)))]

/-- the law / row coordinate of the route of a complex kind -/
def route (typ k : Nat) : Nat := if k = 3 then 3 else if typ = 0 then 2 else if k = 1 then 0 else 2

/-- the columns of a variable of kind `k` at position index i: own column first, then the carrier -/
def cols (typ k i : Nat) (sh : Bool := false) : List Col :=
  if k = 4 then [⟨[(2, 1)], [(2, one)], 0⟩]
  else if k = 5 then [⟨[(3, 1)], [(3, one)], 0⟩]
  else if k = 6 then [⟨[(1, 1)], [(1, one)], 0⟩]
  else if k = 0 then [⟨[(1, 1)], formRow typ i sh, 0⟩]
  else let r := route typ k
    [⟨[(1, 1), (r, 1)], formRow typ i sh ++ [(r, one)], 0⟩, ⟨[(r, 1)], [(r, one)], 1⟩]

/-! ### the wedge on masks (B3) -/

def bitsOf (m : Nat) : List Nat := [0, 1, 2, 3].filter (fun b => m.testBit b)

/-- (-1)^#{coordinates of the key above b} -/
def sgn (key b : Nat) : Int := if (bitsOf key).countP (fun c => b < c) % 2 = 0 then 1 else -1

/-- sign of e_I ∧ e_J = ± e_{I ∪ J} (I, J disjoint) -/
def msgn (I J : Nat) : Int := if ((bitsOf I).flatMap (fun i => (bitsOf J).filter (fun j => j < i))).length % 2 = 0 then 1 else -1

def wedgeLaw (cur : List Int) (v : List (Nat × Int)) : List Int :=
  (List.range 16).map (fun m => v.foldr (fun t acc =>
    if m.testBit t.1 then acc + sgn (m - 2 ^ t.1) t.1 * cur.getD (m - 2 ^ t.1) 0 * t.2 else acc) 0)

def wedgeRow (cur : List KPoly) (v : List (Nat × KPoly)) : List KPoly :=
  (List.range 16).map (fun m => v.foldr (fun t acc =>
    if m.testBit t.1 then padd (kmul (scal (sgn (m - 2 ^ t.1) t.1) (cur.getD (m - 2 ^ t.1) [])) t.2) acc else acc) [])

def unitL : List Int := (List.range 16).map (fun m => if m = 0 then 1 else 0)
def unitR : List KPoly := (List.range 16).map (fun m => if m = 0 then one else [])

/-- the column choices of a variable list (a power-2 variable takes both columns) -/
def choices (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool := false) : List (List Col) :=
  (prodL ((vl.zipIdx).map (fun q =>
    let cs := cols typ q.1.1 q.2 sh
    if q.1.2 = 2 then [cs] else cs.map (fun c => [c])))).map List.flatten

def wpow : Nat → KPoly
  | 0 => one
  | k + 1 => kmul (vP 1) (wpow k)

/-! ### states -/

def bnat (b : Bool) : Nat := if b then 1 else 0

/-- law and row masks of an incoming state (k → K, p → P, u → Up; z_k → zK, z_p → zP, pi → Pp) -/
def inMasks (s : Nat) : Nat × Nat :=
  let b := EL.Transfer.stateList.getD s (false, false, false, false, false, false)
  (bnat b.2.2.1 + 4 * bnat b.1 + 8 * bnat b.2.1, bnat b.2.2.2.2.2 + 4 * bnat b.2.2.2.1 + 8 * bnat b.2.2.2.2.1)

/-- the outgoing state of law and row masks without Up, Pp (U → u, K → k, P → p; Pt → pi, zK → z_k, zP → z_p) -/
def outState (ml mr : Nat) : Option Nat :=
  let b : Bool × Bool × Bool × Bool × Bool × Bool :=
    (ml.testBit 2, ml.testBit 3, ml.testBit 1, mr.testBit 2, mr.testBit 3, mr.testBit 1)
  EL.Transfer.stateList.idxOf? b

def insOf (typ : Nat) : List Nat := if typ = 0 then [1] else List.range 20

/-- the contributions of one wedge pair (law ω, row ω) from the incoming state s -/
def contrib (typ s : Nat) (wl : List Int) (wr : List KPoly) (fac : KPoly) : List (Nat × KPoly) :=
  let I := if typ = 0 then (0, 0) else inMasks s
  (List.range 16).flatMap (fun Jl =>
    let a := wl.getD Jl 0
    if a = 0 || Jl &&& I.1 != 0 then [] else
    (List.range 16).filterMap (fun Jr =>
      let p := wr.getD Jr []
      if p.isEmpty || Jr &&& I.2 != 0 then none else
      let Ml := I.1 ||| Jl
      let Mr := I.2 ||| Jr
      if (bitsOf Ml).length != (bitsOf Mr).length then none else
      let ok := if typ = 0 then !Ml.testBit 0 && !Mr.testBit 0 else Ml.testBit 0 && Mr.testBit 0
      if !ok then none else
      let ml := if typ = 0 then Ml else Ml - 1
      let mr := if typ = 0 then Mr else Mr - 1
      match outState ml mr with
      | none => none
      | some so =>
        if typ = 2 && so != 19 then none
        else some (so, kmul (scal (msgn I.1 Jl * msgn I.2 Jr * a) p) fac)))

/-- collect (so, poly) contributions into the 20 outgoing states -/
def collect (cs : List (Nat × KPoly)) : List KPoly :=
  (List.range 20).map (fun so => cs.foldr (fun c acc => if c.1 = so then padd c.2 acc else acc) [])

/-- **the symbolic letter** of a local monomial: the nonzero entries (s_in, s_out, polynomial) -/
def symLetter (typ : Nat) (vl : List (Nat × Nat)) (sh : Bool := false) : List (Nat × Nat × KPoly) :=
  let ws := (choices typ vl sh).map (fun ch =>
    (ch.foldl (fun acc c => wedgeLaw acc c.law) unitL, ch.foldl (fun acc c => wedgeRow acc c.row) unitR,
      wpow (ch.foldr (fun c a => c.fac + a) 0)))
  (insOf typ).flatMap (fun s =>
    let row := collect (ws.flatMap (fun w => contrib typ s w.1 w.2.1 w.2.2))
    ((List.range 20).zip row).filterMap (fun q => if q.2.isEmpty then none else some (s, q.1, q.2)))

/-! ### vertex substitution -/

/-- the position blocks of a variable list (variables of y_i, then κ) -/
def groups (typ : Nat) (vl : List (Nat × Nat)) : List (List Nat) :=
  let m := if typ = 0 then 1 else 2
  ((vl.zipIdx).filterMap (fun q => if q.1.1 ≤ 3 then some ((List.range m).map (yv q.2)) else none)) ++
    (if typ = 2 then [] else [(List.range m).map kv])

def occurs (L : List (Nat × Nat × KPoly)) (v : Nat) : Bool := L.any (fun e => e.2.2.any (fun t => 0 < dig t.2 v))

def usedGroups (typ : Nat) (vl : List (Nat × Nat)) (L : List (Nat × Nat × KPoly)) : List (List Nat) :=
  (groups typ vl).filter (fun g => g.any (occurs L))

def corners (typ : Nat) : List (List Nat) := if typ = 0 then [[0], [1]] else [[0, 0], [1, 0], [0, 1]]

/-- substitute y = c·n on the listed variables (value 0 or 1): drop the term if a variable with value 0 occurs,
otherwise move the exponents of the variables with value 1 to n -/
def substKey (asg : List (Nat × Nat)) (k : Nat) : Option Nat :=
  if asg.any (fun q => q.2 == 0 && 0 < dig k q.1) then none
  else some (asg.foldr (fun q acc => if q.2 == 1 then acc - dig k q.1 * 16 ^ q.1 + dig k q.1 else acc) k)

def substPoly (asg : List (Nat × Nat)) (p : KPoly) : KPoly :=
  p.foldr (fun t acc => match substKey asg t.2 with | none => acc | some e => padd [(t.1, e)] acc) []

/-- the vertex letter (converted to `Poly` in n, W) -/
def vertexLetter (asg : List (Nat × Nat)) (L : List (Nat × Nat × KPoly)) : List (Nat × Nat × Poly) :=
  L.filterMap (fun e => let p := substPoly asg e.2.2; if p.isEmpty then none else some (e.1, e.2.1, unpack p))

/-- the vertex letters of a monomial in the order of the corner choices of its used blocks -/
def vertexLetters (typ : Nat) (vl : List (Nat × Nat)) : List (List (Nat × Nat × Poly)) :=
  let L := symLetter typ vl
  if L.isEmpty then [] else
  let us := usedGroups typ vl L
  (prodL (us.map (fun _ => corners typ))).map (fun ch => vertexLetter (us.zip ch |>.flatMap (fun q => q.1.zip q.2)) L)

/-! ### comparison with a stored letter -/

def gEntry (V : List (Nat × Nat × Poly)) (x y : Nat) : Poly :=
  V.foldr (fun e acc => if e.1 == x && e.2.1 == y then e.2.2 ++ acc else acc) []

/-- generated letter = stored letter, entrywise (both directions) -/
def letEq (V : List (Nat × Nat × Poly)) (D : Ent) : Bool :=
  V.all (fun e => same e.2.2 (entryP D e.1 e.2.1)) && D.all (fun e => same (gEntry V e.1 e.2.1) (entryP D e.1 e.2.1))

/-! ### the wedge sign is the sign of the transfer -/

def toFin (m : Nat) : Finset (Fin 4) := Finset.univ.filter (fun b => m.testBit b.val)

theorem sgn_eq_wedgeSign : ∀ m : Fin 16, ∀ b : Fin 4, m.val.testBit b.val = false →
    sgn m.val b.val = EL.Transfer.wedgeSign (toFin m.val) {b} := by decide +kernel

theorem msgn_eq_wedgeSign : ∀ I J : Fin 16, I.val &&& J.val = 0 →
    msgn I.val J.val = EL.Transfer.wedgeSign (toFin I.val) (toFin J.val) := by decide +kernel

end EL.LGen
