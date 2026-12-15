/-
  Phase 08 (C): the tail set of the class S88 as sets, in the kernel.

  * candidate pairs: the 144 rise generators × the 33 last columns (`riseL`, `lastL`) = 4,752 pairs;
  * the tail of a pair is computed with packed polynomials in (b, c, W) (variables 0, 1, 2) from the stored letters
    (`tailAtK`); `tail_sem`: its value is the real tail Σ_{m at level 2} R_i(x, m)|_{n=b} · E_j(m, final)|_{n=c};
  * hints (EL.TailData, untrusted): the class of each pair (0 = zero tail), a representative pair and the fingerprint
    (values at (b, c, W) = (7, 13, 101)) of each class, the U, K classes, the sorted orders;
  * kernel checks (TailChunks): zero pairs have all nine components identically zero; every nonzero pair has the same
    canonical tail as its class representative; the fingerprints of the classes are pairwise different (strictly
    increasing along the given order) and nonzero; the same for the U parts (components f, e1, e2), the K rows
    (c, d1, d2) and the P rows (p, q1, q2), the latter equal to mirrored K rows (p, q2, q1) ↦ (c, d1, d2).
  Equal canonical tails have equal values everywhere; different fingerprints give different values at (7, 13, 101).
-/
import EnzymeLoadingLean.Tails
import EnzymeLoadingLean.KPolySem
import EnzymeLoadingLean.TailData

namespace EL.TailCov
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.Tails EL.LGen

/-! ### packing the stored terms -/

/-- a stored term in n, W as a packed term in (b, c, W): n ↦ b (variable 0) for the rise letter -/
def packTR (t : Nat) : Int × Nat := let d := decodeTerm t; (d.1, d.2.getD 0 0 + 256 * d.2.getD 1 0)
/-- n ↦ c (variable 1) for the last letter -/
def packTE (t : Nat) : Int × Nat := let d := decodeTerm t; (d.1, 16 * d.2.getD 0 0 + 256 * d.2.getD 1 0)

def packP (pk : Nat → Int × Nat) (l : List Nat) : KPoly := l.foldr (fun t acc => kmerge [pk t] acc) []

def entryK (pk : Nat → Int × Nat) (D : Ent) (x y : Nat) : KPoly :=
  D.foldr (fun e acc => if e.1 == x && e.2.1 == y then kmerge (packP pk e.2.2) acc else acc) []

/-- the rise generators and last columns as data; `riseL_eq`, `lastL_eq` check them against the definitions -/
def riseL : List Nat := [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,77,78,79,80,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646]
def lastL : List Nat := [165,167,168,170,171,172,173,174,175,176,179,180,181,182,183,184,245,246,247,248,249,250,251,252,254,255,256,261,262,263,264,265,266]


/-- the level-1 → level-2 block of a rise letter and the level-2 → final column of a last letter, packed once -/
def relR (i : Nat) : List (Nat × Nat × KPoly) :=
  ((letterOf 1 i).filter (fun e => 1 ≤ e.1 && e.1 ≤ 9 && 10 ≤ e.2.1 && e.2.1 ≤ 18)).map
    (fun e => (e.1, e.2.1, packP packTR e.2.2))
def colE (j : Nat) : List (Nat × Nat × KPoly) :=
  ((letterOf 2 j).filter (fun e => 10 ≤ e.1 && e.1 ≤ 18 && e.2.1 == 19)).map (fun e => (e.1, e.2.1, packP packTE e.2.2))
def getK (l : List (Nat × Nat × KPoly)) (x y : Nat) : KPoly :=
  l.foldr (fun e acc => if e.1 == x && e.2.1 == y then kmerge e.2.2 acc else acc) []

/-- the tail component at the level-1 state x (packed) -/
def tailAtK (i j x : Nat) : KPoly :=
  lev2.foldr (fun m acc => kmerge (kmul (getK (relR i) x m) (getK (colE j) m 19)) acc) []

/-- the nine components of the tail of the pair (r, e) of the candidate lists -/
def tail9 (r e : Nat) : List KPoly := (List.range 9).map (fun x => tailAtK (riseL.getD r 0) (lastL.getD e 0) (x + 1))

def decZ (n : Nat) : Int := if n % 2 = 1 then -((n / 2 : Nat) : Int) else ((n / 2 : Nat) : Int)
def decL (l : List Nat) : List Int := l.map decZ

def fpKey (k : Nat) : Int := 7 ^ dig k 0 * 13 ^ dig k 1 * 101 ^ dig k 2
def fpP (p : KPoly) : Int := (p.map (fun t => t.1 * fpKey t.2)).sum

/-! ### the checks (kernel, per row / per block, LGChunks style) -/

/-- chunked access to the data (chunks of 100) -/
def gd {α : Type} (C : List (List α)) (k : Nat) (d : α) : α := (C.getD (k / 100) []).getD (k % 100) d

def pc (r e : Nat) : Nat := (gd TailData.pairClsC r []).getD e 0
def rp (k : Nat) : Nat × Nat := gd TailData.repPairC k (0, 0)

/-- a stored class term: key + 4096 · (2|c| + [c < 0]) -/
def decK (n : Nat) : Int × Nat := (decZ (n / 4096), n % 4096)
/-- the stored canonical tail of class k (nine components) -/
def ct (k : Nat) : List KPoly := (gd TailData.clsTailC k []).map (fun c => c.map decK)

/-- one rise generator: every pair is zero or has exactly the stored tail of its class -/
def rowOK (r : Nat) : Bool :=
  (List.range 33).all (fun e =>
    let c := pc r e
    if c == 0 then (tail9 r e).all (·.isEmpty) else c ≤ 2907 && tail9 r e == ct (c - 1))

def nz (l : List Int) : Bool := l.any (· != 0)

/-- one class (data only): its pair, its fingerprint, its U part, K row and mirrored P row -/
def classOK (k : Nat) : Bool :=
  let D := ct k
  pc (rp k).1 (rp k).2 == k + 1 && D.length == 9 && D.map fpP == decL (gd TailData.clsFPC k []) &&
  nz (decL (gd TailData.clsFPC k [])) &&
  (let u := gd TailData.uOfC k 0
   if u == 0 then (D.take 3).all (·.isEmpty) else
   let q := gd TailData.uRepC (u - 1) 0
   u ≤ 1716 && gd TailData.uOfC q 0 == u && D.take 3 == (ct q).take 3 &&
     (D.take 3).map fpP == decL (gd TailData.uFPC (u - 1) []) && nz (decL (gd TailData.uFPC (u - 1) []))) &&
  (let kk := gd TailData.kOfC k 0
   if kk == 0 then ((D.drop 3).take 3).all (·.isEmpty) else
   let q := gd TailData.kRepC (kk - 1) 0
   kk ≤ 1178 && gd TailData.kOfC q 0 == kk && (D.drop 3).take 3 == ((ct q).drop 3).take 3 &&
     ((D.drop 3).take 3).map fpP == decL (gd TailData.kFPC (kk - 1) []) && nz (decL (gd TailData.kFPC (kk - 1) []))) &&
  (let pp := gd TailData.pOfC k 0
   if pp == 0 then (D.drop 6).all (·.isEmpty) else
   let q := gd TailData.kRepC (pp - 1) 0
   pp ≤ 1178 && [D.getD 6 [], D.getD 8 [], D.getD 7 []] == ((ct q).drop 3).take 3)

/-- lexicographic order of fingerprint vectors -/
def lexLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && lexLt as bs)

def chainLt : List (List Int) → Bool
  | a :: b :: l => lexLt a b && chainLt (b :: l)
  | _ => true

def sortedOK (fpC : List (List (List Nat))) (n : Nat) (ord : List Nat) : Bool :=
  ord.length == n && ord.all (· < n) && chainLt (ord.map (fun i => decL (gd fpC i [])))

end EL.TailCov
