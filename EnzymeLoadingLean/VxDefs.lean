/-
  Phase 12 (vertex classes): the statement side of the chain-stop certificates, written by hand
  (transcribed from review/lib/vertex.py, deadparts.py, uparts.py of v2.31 in the z-free form of converter/vx_search.py).

  z = W + 1 is a region variable (z ≥ 0); the forms of Theorem 25 enter only as constraints:
    Q-forms  z² − β (z + 1) + δ  (written z² − β z − (β − δ) for the last form),  z − β,  z (z − β).
  Region U (stop on L − 2 at odd T, stop on 0; m ≥ 1, with the extra constraint S₀ ≥ 1), variables 0..6:  A, B, C, N0, S0, S1, Z
    a = 1 + A, b = 1 + B, c = 1 + C, n₀ = 1 + N0, S₀ = Σ_{odd j ≤ T}, S₁ = Σ_{even 1 ≤ j ≤ T}, Π = pr(1, T) = 1 + S₀ + S₁, z = Z.
  Region D (stops 1 ≤ τ ≤ T; stop on L − 2 at even T in the slice τ = 1), variables 0..9:
    A, B, C, N0, R0, R1, V, E1, E2, Z   (prefix sums of tiers 1..τ−1, ν = n_τ = 1 + V, segment sums of τ+1..T).
  Slices: sl = 1 (τ = 1: R0 = R1 = 0, E1 = 1 + E1'), sl = 3 (τ ≥ 3 odd: R0 = 2 + R0', R1 = 1 + R1', E1 = 1 + E1').
  T = m (cut L − 3), L = m + 3, t = m + 1; the key (par, s₁, s₂, big) of `EL.ULowM` (par = [t odd], so todd = !par).
-/
import EnzymeLoadingLean.ULowM

namespace EL.Vx
open EL EL.LGen Expr

/-! ### the cut forms -/

/-- symbolic quantities of a region -/
structure Rg where
  a : Expr
  b : Expr
  c : Expr
  n0 : Expr
  Pi : Expr
  S0 : Expr
  S1 : Expr
  z : Expr

def Rg.Pp (q : Rg) : Expr := (q.n0 + 1) * q.Pi
def Rg.Xp (q : Rg) : Expr := q.Pp + q.S0
def Rg.Zp (q : Rg) : Expr := q.n0 * q.Pi + q.S1
def Rg.d1 (q : Rg) (todd : Bool) : Expr := (q.a + 1) * q.S0 + (if todd then 1 else q.a)
def Rg.bL1 (q : Rg) (todd : Bool) : Expr := q.b * ((q.a + 1) * q.Pp * (q.c + 2) + q.c * q.d1 todd)
def Rg.dL1 (q : Rg) : Expr := 2 * q.b * (q.a + 1) * q.Pp
def Rg.d2 (q : Rg) (todd : Bool) : Expr := q.S0 + (if todd then 0 else 1)
def Rg.bL2 (q : Rg) (todd : Bool) : Expr :=
  q.a * ((q.Pp - q.d2 todd) * (q.b + 1) * (q.c + 2) + 2 * q.d2 todd * (q.b + 1) * (q.c + 1)) + q.b * (q.c + 1)
def Rg.Spar (q : Rg) (todd : Bool) : Expr := if todd then q.S0 else q.S1
def Rg.Soth (q : Rg) (todd : Bool) : Expr := if todd then q.S1 else q.S0
def Rg.b0 (q : Rg) (todd : Bool) : Expr :=
  q.n0 * q.Pi * (q.a + 1) * (q.b + 1) * (q.c + 2) + (q.a + 1) * (q.b + 1) * ((q.c + 1) * q.Spar todd + q.Soth todd)
    + q.a * (q.b + 1) + q.b * (q.c + 1)
def Rg.e (q : Rg) : Expr := (q.b + 1) * (q.a + 1) * q.S0 + q.b
def Rg.XL (q : Rg) : Expr := (q.a + 1) * q.Xp + q.a
def Rg.ZL (q : Rg) : Expr := (q.a + 1) * q.Zp
def Rg.bL (q : Rg) (todd : Bool) : Expr :=
  if todd then (q.c + 1) * (q.b + 1) * ((q.a + 1) * q.Zp + q.a) + q.c * (2 * q.e + 1)
  else q.c * (q.b + 1) * q.XL + q.ZL + q.c
def Rg.bmd (q : Rg) (todd : Bool) : Expr :=
  if todd then q.bL todd - (q.b + 1) * ((q.a + 1) * q.Zp + q.a)
  else q.ZL * q.c * (q.b - 1) + 2 * q.b * q.c * (q.XL - (q.a + 1) * q.Pp) + q.b * q.c

/-- the constraints of the cut (Q_{L-1}, Q_L, z − β and z(z − β) for β_{L-1}, β_{L-2}, β_0, β_L) -/
def Rg.cutG (q : Rg) (todd : Bool) : List Expr :=
  [q.z * q.z - q.bL1 todd * (q.z + 1) + q.dL1, q.z * q.z - q.bL todd * q.z - q.bmd todd,
   q.z - q.bL1 todd, q.z * (q.z - q.bL1 todd), q.z - q.bL2 todd, q.z * (q.z - q.bL2 todd),
   q.z - q.b0 todd, q.z * (q.z - q.b0 todd), q.z - q.bL todd, q.z * (q.z - q.bL todd)]

/-! ### region U -/

def rgU : Rg := ⟨1 + var 0, 1 + var 1, 1 + var 2, 1 + var 3, 1 + var 4 + var 5, var 4, var 5, var 6⟩

/-! ### region D -/

structure RD where
  R0 : Expr
  R1 : Expr
  E1 : Expr
  E2 : Expr

def rdOf (sl : Nat) : RD :=
  if sl = 1 then ⟨0, 0, 1 + var 7, var 8⟩
  else if sl = 3 then ⟨2 + var 4, 1 + var 5, 1 + var 7, var 8⟩
  else ⟨var 4, var 5, var 7, var 8⟩

def nuD : Expr := 1 + var 6
def n0D : Expr := 1 + var 3
def RD.Ppre (r : RD) : Expr := 1 + r.R0 + r.R1
def RD.Pim1 (r : RD) : Expr := (n0D + 1) * r.Ppre
def RD.Xm1 (r : RD) : Expr := r.Pim1 + r.R0
def RD.Lam (r : RD) : Expr := 1 + r.E1 + r.E2
def RD.S0 (r : RD) (todd tauodd : Bool) : Expr :=
  r.R0 * (nuD + 1) * r.Lam + (if tauodd then nuD * r.Lam else 0) + (if todd then r.E1 else r.E2)
def RD.S1 (r : RD) (todd tauodd : Bool) : Expr :=
  r.R1 * (nuD + 1) * r.Lam + (if tauodd then 0 else nuD * r.Lam) + (if todd then r.E2 else r.E1)
def RD.Pi (r : RD) : Expr := r.Ppre * (nuD + 1) * r.Lam

def rgD (r : RD) (todd tauodd : Bool) : Rg :=
  ⟨1 + var 0, 1 + var 1, 1 + var 2, n0D, r.Pi, r.S0 todd tauodd, r.S1 todd tauodd, var 9⟩

/-- the rule form of the stop tier τ -/
def RD.dt (r : RD) (tauodd : Bool) : Expr := r.R0 + (if tauodd then 1 else 0)
def RD.bt (r : RD) (q : Rg) (tauodd : Bool) : Expr :=
  nuD * ((r.Pim1 - r.dt tauodd) * r.Lam * (q.a + 1) * (q.b + 1) * (q.c + 2)
    + 2 * r.dt tauodd * r.Lam * (q.a + 1) * (q.b + 1) * (q.c + 1))
    + (q.a + 1) * (q.b + 1) * ((q.c + 1) * r.E1 + r.E2) + q.a * (q.b + 1) + q.b * (q.c + 1)
def RD.dlt (r : RD) (q : Rg) : Expr := (2 * nuD * r.Pim1 + 1) * r.Lam * (q.a + 1) * (q.b + 1) - 1

/-- the extra last form of even T in the slice τ = 1 -/
def RD.e2x (r : RD) (q : Rg) : Expr := (nuD * r.Lam + r.E1) * (q.a + 1) * (q.b + 1) + q.b
def RD.bx (r : RD) (q : Rg) : Expr :=
  q.n0 * nuD * r.Lam * (q.a + 1) * (q.b + 1) * (q.c + 1) + q.c * (2 * r.e2x q + 1)
    + (r.E2 * (q.a + 1) * (q.b + 1) + q.a * (q.b + 1)) * (q.c + 1)
def RD.dx (r : RD) (q : Rg) : Expr := (q.b + 1) * (q.n0 * nuD * r.Lam * (q.a + 1) + r.E2 * (q.a + 1) + q.a)

def gD (sl : Nat) (todd tauodd : Bool) : List Expr :=
  let r := rdOf sl
  let q := rgD r todd tauodd
  q.cutG todd ++ [q.z * q.z - r.bt q tauodd * (q.z + 1) + r.dlt q, q.z - r.bt q tauodd, q.z * (q.z - r.bt q tauodd)]
    ++ (if sl = 1 then [q.z * q.z - r.bx q * q.z - (r.bx q - r.dx q), q.z - r.bx q, q.z * (q.z - r.bx q)] else [])

/-! ### the U part, the direction and the stops -/

/-- a KPoly in (b, c, W) as an expression -/
def kz (p : List (Int × Nat)) (b c W : Expr) : Expr :=
  List.foldr (fun (t : Int × Nat) acc => Expr.const t.1 * b ^ (dig t.2 0) * c ^ (dig t.2 1) * W ^ (dig t.2 2) + acc) 0 p

/-- `sgn s e` = e (s) or −e -/
def sgn (s : Bool) (e : Expr) : Expr := if s then e else -e

/-- the moduli |d₁|, |d₂| on the key (d = −s_U) -/
def absd (q : Rg) (s1p s2p : List (Int × Nat)) (g1 g2 : Bool) : Expr × Expr :=
  (sgn g1 (-(kz s1p q.b q.c (q.z - 1))), sgn g2 (-(kz s2p q.b q.c (q.z - 1))))

/-- PREM-SIDED: larger side X M + Z m, smaller side (X − 1) M + (Z + 1) m -/
def piece (M m X Z : Expr) (larger : Bool) : Expr := if larger then X * M + Z * m else (X - 1) * M + (Z + 1) * m

/-- the sign of the multiplier of a letter for n ≥ 1 (constant there) -/
def gpos (l : EL.Letters.LData) : Bool := decide (0 ≤ l.gc + l.gn) && decide (0 ≤ l.gc + 2 * l.gn)

/-- the bound of the contribution of the letter l (size nv) on the direction (e₁ |d₁|, e₂ |d₂|), with PREM-SIDED at the
tier below (X, Z; parity `pe` = tier even) -/
def letB (l : EL.Letters.LData) (nv : Expr) (e1 e2 : Bool) (ad : Expr × Expr) (big : Bool) (X Z : Expr) (pe : Bool) :
    Expr :=
  let lin := (Expr.const l.ac + Expr.const l.an * nv) * sgn e1 ad.1 + (Expr.const l.bc + Expr.const l.bn * nv) * sgn e2 ad.2
  if l.gc = 0 ∧ l.gn = 0 then lin else
    let gp := gpos l
    let gabs := sgn gp (Expr.const l.gc + Expr.const l.gn * nv)
    let f1 := if gp then e1 else !e1
    let f2 := if gp then e2 else !e2
    let fb := if big then f2 else f1
    let larger := if pe then fb else !fb
    let M := if big then ad.2 else ad.1
    let m := if big then ad.1 else ad.2
    lin + gabs * piece M m X Z larger

/-- the nine points of H₀ as (const, n₀-coefficient) pairs (`EL.Support.H0`) -/
def h0pts : List ((Int × Int) × (Int × Int)) :=
  [((0, 0), (0, 0)), ((0, 1), (0, -1)), ((0, -1), (0, 1)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 1), (0, -1)),
   ((0, -1), (1, 1)), ((1, -1), (0, 1)), ((0, 1), (1, -1))]

def h0v (k : Nat) (n0 : Expr) (e1 e2 : Bool) (ad : Expr × Expr) : Expr :=
  let p := h0pts.getD k ((0, 0), (0, 0))
  (Expr.const p.1.1 + Expr.const p.1.2 * n0) * sgn e1 ad.1 + (Expr.const p.2.1 + Expr.const p.2.2 * n0) * sgn e2 ad.2

/-- the contribution of the letter l on the tier 1 with the exact h₀ at the point k -/
def letH0 (l : EL.Letters.LData) (nv n0 : Expr) (e1 e2 : Bool) (ad : Expr × Expr) (k : Nat) : Expr :=
  let lin := (Expr.const l.ac + Expr.const l.an * nv) * sgn e1 ad.1 + (Expr.const l.bc + Expr.const l.bn * nv) * sgn e2 ad.2
  if l.gc = 0 ∧ l.gn = 0 then lin else
    let gp := gpos l
    let gabs := sgn gp (Expr.const l.gc + Expr.const l.gn * nv)
    let f1 := if gp then e1 else !e1
    let f2 := if gp then e2 else !e2
    lin + gabs * h0v k n0 f1 f2 ad

/-! ### the inequalities -/

/-- an item: kind 0 = stop on L − 2 (letter i), 1 = stop on 0 (point k), 2 = stop on τ (tauodd, slice sl, letter i,
point k for sl = 1) -/
structure Item where
  kind : Nat
  tauodd : Bool
  sl : Nat
  li : Nat
  pt : Nat
  deriving Repr

def letOf (i : Nat) : EL.Letters.LData := EL.Letters.letterData.getD i ⟨0, 0, 0, 0, 0, 0⟩

/-- target and constraints from a region, its constraints and the bound C(|d₁|, |d₂|) -/
def mkI (sf s1p s2p : List (Int × Nat)) (g1 g2 big : Bool) (q : Rg) (G : List Expr) (C : Expr × Expr → Expr)
    (X : List Expr := []) : Expr × List Expr :=
  let ad := absd q s1p s2p g1 g2
  (kz sf q.b q.c (q.z - 1) - C ad, G ++ [ad.1, ad.2, (if big then ad.2 else ad.1) - (if big then ad.1 else ad.2)] ++ X)

def PnE (g1 : Bool) (ad : Expr × Expr) : Expr := if g1 then ad.2 else ad.1
def PqE (g1 : Bool) (ad : Expr × Expr) : Expr := if g1 then ad.1 else ad.2

/-- the bound C of a stop on τ ≥ 1 (slice sl): (a + 1)(Λ term + E1 Pq + E2 Pn) + a Pn -/
def Ctau (q : Rg) (r : RD) (g1 : Bool) (term : Expr) (ad : Expr × Expr) : Expr :=
  (q.a + 1) * (r.Lam * term + r.E1 * PqE g1 ad + r.E2 * PnE g1 ad) + q.a * PnE g1 ad

/-- the bound C of the stop on 0 -/
def C0 (q : Rg) (todd g1 : Bool) (term : Expr) (ad : Expr × Expr) : Expr :=
  (q.a + 1) * ((1 + q.S0 + q.S1) * term + q.Spar todd * PqE g1 ad + q.Soth todd * PnE g1 ad) + q.a * PnE g1 ad

/-- (target F, constraints G) of an item for the U part (sf, s1, s2) and the key -/
def ineq (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) : Expr × List Expr :=
  let par := key.1
  let g1 := key.2.1
  let g2 := key.2.2.1
  let big := key.2.2.2
  let todd := !par
  if it.kind = 0 then
    if todd then
      mkI sf s1p s2p g1 g2 big rgU (rgU.cutG true)
        (fun ad => letB (letOf it.li) rgU.a g1 g2 ad big rgU.Xp (2 * rgU.Pp - 1 - rgU.Xp) false) [rgU.S0 - 1]
    else
      mkI sf s1p s2p g1 g2 big (rgD (rdOf 1) false true) (gD 1 false true)
        (fun ad => letB (letOf it.li) (rgD (rdOf 1) false true).a g1 g2 ad big (rgD (rdOf 1) false true).Xp
          (2 * (rgD (rdOf 1) false true).Pp - 1 - (rgD (rdOf 1) false true).Xp) true)
  else if it.kind = 1 then
    mkI sf s1p s2p g1 g2 big rgU (rgU.cutG todd) (fun ad =>
      C0 rgU todd g1 (h0v it.pt rgU.n0 (if todd then g1 else !g1) (if todd then g2 else !g2) ad) ad) [rgU.S0 - 1]
  else
    let e1 := if it.tauodd == todd then !g1 else g1
    let e2 := if it.tauodd == todd then !g2 else g2
    mkI sf s1p s2p g1 g2 big (rgD (rdOf it.sl) todd it.tauodd) (gD it.sl todd it.tauodd) (fun ad =>
      Ctau (rgD (rdOf it.sl) todd it.tauodd) (rdOf it.sl) g1
        (if it.sl = 1 then letH0 (letOf it.li) nuD n0D e1 e2 ad it.pt
         else letB (letOf it.li) nuD e1 e2 ad big (rdOf it.sl).Xm1 (2 * (rdOf it.sl).Pim1 - 1 - (rdOf it.sl).Xm1)
          it.tauodd) ad)

/-- the check of one item: multipliers (generator index, polynomial ≥ 0) of degree ≤ 1 -/
def itemOK (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (it : Item) (D : Nat) (cert : List (Nat × Poly)) :
    Bool :=
  let fg := ineq sf s1p s2p key it
  EL.ULowM.certOK fg.1.toPoly (fg.2.map Expr.toPoly) D (cert.map (fun q => ([q.1], q.2)))

end EL.Vx
