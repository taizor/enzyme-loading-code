/-
  Phase 27: the K and P rows of the class that rises at L - 2 (Proposition S91, (C2) and (C3)), by the Kronecker test.

  A tail of the class is (rise letter r on tier L - 2) (single-variable letter s on tier L - 1, level 2) (last letter e on
  tier L).  Its K row (states 4, 5, 6) and P row (states 7, 9, 8, mirrored) are Σ_p B_p u_p over the three parts p of
  the level 2 states (10-12, 13-15, 16-18): B_p the 3 × 3 block of the rise letter (in a, W), u_p the part of the level-2
  vector v₂ = S(b) col_e(c) (in b, c, W), a = n_{L-2}, b = n_{L-1}, c = n_L.  The test below is linear in u_p, and the
  924 × 3 parts u_p are nonnegative combinations (Cramer coefficients of a triangle, checked by the Kronecker test) of
  14, 14 and 12 generator parts; so the test is checked only for the block representatives and the generators (9,888
  tests in place of the 46,420 rows of v2.31).  With Ka = b (c + 2)(a + 1), z = W + 1, zp = z - b c the test is
      k₁ (Ka z - 2 zp) ∓ s_c Ka ∓ k₂ (2 zp - Ka) ≥ 0   (four signs)
  in the variables A = a - 1, B = b - 1, C = c - 1, w = z - 2 Ka - b c (all ≥ 0 by Lemma S89, `S89_all`).  It replaces
  the box test of v2.31 (verify_rise2.py: s_K1 D' E - |s_c| κ(a + 1) E - |s_K2|(...)) by the simpler bound of
  `EL.PrefixKP.prefix_K` at Π' ≤ zp / Ka.
-/
import EnzymeLoadingLean.KronTree
import EnzymeLoadingLean.S82
import EnzymeLoadingLean.S91KPData

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone

/-! ### images of the letter variables in (A, B, C, w) -/

def vA : Poly := [(1, [1])]
def vB : Poly := [(1, [0, 1])]
def vC : Poly := [(1, [0, 0, 1])]
def vw : Poly := [(1, [0, 0, 0, 1])]
def cP (k : Int) : Poly := [(k, [])]
def iA : Poly := cP 1 ++ vA
def iB : Poly := cP 1 ++ vB
def iC : Poly := cP 1 ++ vC
/-- Ka = b (c + 2)(a + 1) -/
def iKa : Poly := mulF (mulF iB (cP 2 ++ iC)) (cP 1 ++ iA)
/-- W = 2 Ka + b c + w - 1 -/
def iW : Poly := scaleT 2 iKa ++ mulF iB iC ++ vw ++ cP (-1)

/-- tier 0: rise (n = a), 1: single letter (n = b), 2: last letter (n = c), 3: constants in (a, b, c, W),
4: generator parts in (b, c, W) -/
def img : Nat → List Poly
  | 0 => [iA, iW]
  | 1 => [iB, iW]
  | 2 => [iC, iW]
  | 3 => [iA, iB, iC, iW]
  | _ => [iB, iC, iW]

/-! ### the constants of the test (variables a = 0, b = 1, c = 2, W = 3 on tier 3) -/

def ya : Poly := [(1, [1])]
def yb : Poly := [(1, [0, 1])]
def yc : Poly := [(1, [0, 0, 1])]
def yW : Poly := [(1, [0, 0, 0, 1])]
def kaP : Poly := mulF (mulF yb (cP 2 ++ yc)) (cP 1 ++ ya)
/-- zp = W + 1 - b c -/
def zpP : Poly := yW ++ cP 1 ++ scaleT (-1) (mulF yb yc)
/-- Dz = Ka (W + 1) - 2 zp -/
def dzP : Poly := mulF kaP (yW ++ cP 1) ++ scaleT (-2) zpP
/-- Q = 2 zp - Ka -/
def qP : Poly := scaleT 2 zpP ++ scaleT (-1) kaP

/-! ### the letters, the blocks and the parts -/

/-- the 28 single-variable middle letters (`EL.PrefixKP.midHint`) -/
def singles : List Nat := [0, 1, 2, 3, 4, 5, 6, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542,
  543, 544, 545, 546, 547, 548, 549]

def rL (r : Nat) : Ent := letterOf 1 (riseL.getD r 0)
def sL (s : Nat) : Ent := letterOf 1 (singles.getD s 0)
def eL (e : Nat) : Ent := letterOf 2 (lastL.getD e 0)

def zeroE : KE := .fac 3 []
def sumE (l : List Nat) (f : Nat → KE) : KE := l.foldr (fun m acc => .add (f m) acc) zeroE
def negE (x : KE) : KE := .mul (.fac 3 (cP (-1))) x

/-- the rows of a side: K (states 4, 5, 6), P mirrored (states 7, 9, 8) -/
def rowX (side i : Nat) : Nat :=
  if side = 0 then (if i = 0 then 4 else if i = 1 then 5 else 6) else (if i = 0 then 7 else if i = 1 then 9 else 8)

/-- entry (i, j) of the block of part p of rise r on a side -/
def bE (r side p i j : Nat) : Poly := entryP (rL r) (rowX side i) (10 + 3 * p + j)

/-- the coefficient of u_j in the test: B₁ⱼ Dz - s₁ B₀ⱼ Ka - s₂ B₂ⱼ Q -/
def linT (r side p : Nat) (s1 s2 : Int) (j : Nat) : KE :=
  .add (.mul (.fac 0 (bE r side p 1 j)) (.fac 3 dzP))
    (.add (.mul (.fac 3 (cP (-s1))) (.mul (.fac 0 (bE r side p 0 j)) (.fac 3 kaP)))
      (.mul (.fac 3 (cP (-s2))) (.mul (.fac 0 (bE r side p 2 j)) (.fac 3 qP))))

/-- generator part g of part p (entry j, in b, c, W) -/
def gP (p g j : Nat) : Poly := ((S91Data.gens.getD p []).getD g []).getD j []

/-- the test of (block of r, generator g) -/
def genT (r side p g : Nat) (s1 s2 : Int) : KE := sumE [0, 1, 2] (fun j => .mul (linT r side p s1 s2 j) (.fac 4 (gP p g j)))

/-- entry m of the level-2 vector of (s, e): Σ_m' S[m, m'] E[m', 19] -/
def v2T (s e m : Nat) : KE := sumE lev2 (fun m' => .mul (.fac 1 (entryP (sL s) m m')) (.fac 2 (entryP (eL e) m' 19)))

def uT (s e p j : Nat) : KE := v2T s e (10 + 3 * p + j)
def gT (p g j : Nat) : KE := .fac 4 (gP p g j)

def det3T (x y z : Nat → KE) : KE :=
  .add (.mul (x 0) (.add (.mul (y 1) (z 2)) (negE (.mul (y 2) (z 1)))))
    (.add (negE (.mul (x 1) (.add (.mul (y 0) (z 2)) (negE (.mul (y 2) (z 0))))))
      (.mul (x 2) (.add (.mul (y 0) (z 1)) (negE (.mul (y 1) (z 0))))))

def orE (o : Bool) (x : KE) : KE := if o then x else negE x

/-! ### the checks -/

def SK : Nat := 7
def wK : Nat := 40

def ptK : Nat → Nat → Int := fun t j => evalZ (Xk SK wK) ((img t).getD j one)

def boundOK (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV img e v < SK)) && decide (nA img e < 2 ^ (wK - 1))
def chkE (e : KE) : Bool := boundOK e && kronOK SK wK (evZ ptK e)
def posE (e : KE) : Bool := boundOK e && kronPos SK wK (evZ ptK e)

def signs : List (Int × Int) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- the tests of a representative rise r for (side, part) -/
def genOK (side p r : Nat) : Bool :=
  (List.range (S91Data.gens.getD p []).length).all (fun g => signs.all (fun σ => chkE (genT r side p g σ.1 σ.2)))

def triT (t : Nat) : Nat × Nat × Nat × Nat × Bool := S91Data.tris.getD t (0, 0, 0, 0, true)

/-- a triangle: its determinant (with the orientation) is positive -/
def triOK (t : Nat) : Bool :=
  let q := triT t
  posE (orE q.2.2.2.2 (det3T (gT q.1 q.2.1) (gT q.1 q.2.2.1) (gT q.1 q.2.2.2.1)))

/-- membership of the part p of (s, e) in triangle t: the three Cramer numerators (with the orientation) are ≥ 0 -/
def memOK1 (s e p t : Nat) : Bool :=
  let q := triT t
  decide (t < S91Data.tris.length) && decide (q.1 = p) &&
  chkE (orE q.2.2.2.2 (det3T (uT s e p) (gT p q.2.2.1) (gT p q.2.2.2.1))) &&
  chkE (orE q.2.2.2.2 (det3T (gT p q.2.1) (uT s e p) (gT p q.2.2.2.1))) &&
  chkE (orE q.2.2.2.2 (det3T (gT p q.2.1) (gT p q.2.2.1) (uT s e p)))

def memOK (s e : Nat) : Bool :=
  (List.range 3).all (fun p => memOK1 s e p ((S91Data.memH.getD (33 * s + e) []).getD p 0))

/-- the block of (side, part) of rise r is zero or equal to that of a representative -/
def repOK (r : Nat) : Bool :=
  (List.range 2).all (fun side => (List.range 3).all (fun p =>
    match (S91Data.repH.getD r []).getD (3 * side + p) none with
    | none => (List.range 3).all (fun i => (List.range 3).all (fun j => isZ (bE r side p i j)))
    | some r' => decide (r' ∈ S91Data.reps.getD (3 * side + p) []) &&
        (List.range 3).all (fun i => (List.range 3).all (fun j => same (bE r side p i j) (bE r' side p i j)))))

end EL.S91
