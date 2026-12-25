/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, the rise letter: the definitions of the kernel checks.

  With X = X_{j-1}, Z = Z_{j-1}, ε = [j - 1 even], n = n_j the row before the rise is a sum of
    a U part (1, y₁, y₂), y in the polygon with the eight vertices of the sided bound F (`FsE`),
    a K part D₁ (c, D₁, D₂)/D₁ and a P part, in boxes with four vertices (`Kq`),
  so a linear condition on the new row holds when it holds at the vertices.  The conditions are those of `Inv2` at the
  cut j, multiplied by V = W - X_j; they are polynomials in n, X - Z, Z and W on W ≥ 4 X_j + 2 Z_j - 1.
  For nine letters per block the U part is a chain step (`tmpl`); their stop condition is only used together with an alive
  K or P part (`pairs`), the dead prefixes are treated by `dead_joint` in S135Rise.
-/
import EnzymeLoadingLean.S135Prefix
import EnzymeLoadingLean.S140Def

namespace EL.S135
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.S98 EL.S140

/-- X = Z + b, X_j, Z_j, W as polynomials; e = true: j - 1 even -/
def pX : Poly := iC ++ iB
def pXj (e : Bool) : Poly := mulF (cP 1 ++ iA) pX ++ (if e then iA else [])
def pZj (e : Bool) : Poly := mulF (cP 1 ++ iA) iC ++ (if e then [] else iA)
def pW (e : Bool) : Poly := scaleT 4 (pXj e) ++ scaleT 2 (pZj e) ++ vw ++ cP (-1)

def imgR (e : Bool) : Nat → List Poly
  | 0 => [iA, pW e]
  | _ => [iA, pX, iC, pW e]

def SR : Nat := 5
def wR : Nat := 32
def ptR (e : Bool) : Nat → Nat → Int := fun t j => evalZ (Xk SR wR) ((imgR e t).getD j one)
def chkR (e : Bool) (k : KE) : Bool := (List.range 4).all (fun v => decide (dgV (imgR e) k v < SR)) &&
  decide (nA (imgR e) k < 2 ^ (wR - 1)) && kronOK SR wR (evZ (ptR e) k)

/-- the quantities: n, X, Z, W, X_j, Z_j, V = W - X_j, the stop bound n (X + ε) -/
def kn : KE := .fac 3 [(1, [1])]
def kX : KE := .fac 3 [(1, [0, 1])]
def kZ : KE := .fac 3 [(1, [0, 0, 1])]
def kW : KE := .fac 3 [(1, [0, 0, 0, 1])]
def k1 : KE := cE 1
def kXj (e : Bool) : KE := .fac 3 ([(1, [1, 1]), (1, [0, 1])] ++ (if e then [(1, [1])] else []))
def kZj (e : Bool) : KE := .fac 3 ([(1, [1, 0, 1]), (1, [0, 0, 1])] ++ (if e then [] else [(1, [1])]))
def kV (e : Bool) : KE := subE kW (kXj e)
def kS (e : Bool) : KE := .fac 3 ([(1, [1, 1])] ++ (if e then [(1, [1])] else []))
/-- X_j - ε (= X_j - 1 + ε_j) and X_j - 1 + ε (= X_j - ε_j) -/
def kHi (e : Bool) : KE := if e then subE (kXj e) k1 else kXj e
def kLo (e : Bool) : KE := if e then kXj e else subE (kXj e) k1

abbrev Vec := List (Nat × KE)
/-- the vertices of the U part -/
def vU (e : Bool) : List Vec :=
  let X1 := subE kX k1
  let Z1 := KE.add kZ k1
  let o := cE 0
  let V := [(kX, negE kZ), (Z1, negE X1), (kX, o), (o, kX), (negE kZ, kX), (negE X1, Z1), (negE X1, o), (o, negE X1)]
  V.map (fun q => [(1, k1), (2, if e then q.1 else negE q.1), (3, if e then q.2 else negE q.2)])
def vK : List Vec := [k1, negE k1].flatMap (fun c => [kX, negE kX].map (fun d => [(4, c), (5, subE kW kX), (6, d)]))
def vP : List Vec := [k1, negE k1].flatMap (fun c => [kX, negE kX].map (fun d => [(7, c), (9, subE kW kX), (8, d)]))

/-- the new row at state y -/
def newR (M : Ent) (v : Vec) (y : Nat) : KE := v.foldr (fun q acc => .add (.mul q.2 (.fac 0 (entryP M q.1 y))) acc) (cE 0)

/-- a block: the lead, the side entry, y (with its sign), as functions of the vertex -/
structure Bl where
  L : KE
  p : KE
  y : KE
  q : KE
def blK (M : Ent) (v : Vec) : Bl := ⟨newR M v 10, newR M v 11, negE (newR M v 12), newR M v 18⟩
def blP (M : Ent) (v : Vec) : Bl := ⟨newR M v 14, newR M v 13, newR M v 15, newR M v 18⟩
def Bl.add (a b : Bl) : Bl := ⟨.add a.L b.L, .add a.p b.p, .add a.y b.y, .add a.q b.q⟩

/-- the conditions that are used for every part: V |p| ≤ X_j L, the global bounds, L ≥ 0 -/
def gOK (e : Bool) (b : Bl) : Bool :=
  let c := chkR e
  let Vp := KE.mul (kV e) b.p
  let R := KE.mul (KE.mul (kXj e) (.add (kZj e) (cE 2))) b.L
  let g1 := KE.add (.mul (kV e) (subE (.mul (kHi e) b.L) b.y)) R
  let g2 := KE.add (.mul (kV e) (.add (.mul (kLo e) b.L) b.y)) R
  c b.L && c (subE (.mul (kXj e) b.L) Vp) && c (.add (.mul (kXj e) b.L) Vp) &&
    c (subE g1 Vp) && c (.add g1 Vp) && c (subE g2 Vp) && c (.add g2 Vp)
/-- the stop condition with the KP lead: V |y| ≤ (V sc + X_j (Z_j + 1)) L + V q - V |p| -/
def sOK (e : Bool) (b : Bl) : Bool :=
  let c := chkR e
  let Vp := KE.mul (kV e) b.p
  let R := KE.mul (KE.mul (kXj e) (.add (kZj e) k1)) b.L
  let g1 := KE.add (.mul (kV e) (.add (subE (.mul (kS e) b.L) b.y) b.q)) R
  let g2 := KE.add (.mul (kV e) (.add (.add (.mul (kS e) b.L) b.y) b.q)) R
  c (subE g1 Vp) && c (.add g1 Vp) && c (subE g2 Vp) && c (.add g2 Vp)
/-- the KP row -/
def kOK (e : Bool) (M : Ent) (v : Vec) : Bool :=
  [16, 17].all (fun x => chkR e (subE (newR M v 18) (newR M v x)) && chkR e (.add (newR M v 18) (newR M v x)))

/-- the rises: a block 1 → 2 -/
def isRise (M : Ent) : Bool := !(blkZ 1 2 M)
def partG (e : Bool) (M : Ent) : Bool := (vU e ++ vK ++ vP).all (fun v => gOK e (blK M v) && gOK e (blP M v) && kOK e M v)
def partS (e : Bool) (M : Ent) : Bool := (vK ++ vP).all (fun v => sOK e (blK M v) && sOK e (blP M v))
def stU (e : Bool) (bl : Ent → Vec → Bl) (M : Ent) : Bool := (vU e).all (fun v => sOK e (bl M v))
def pairs (e : Bool) (bl : Ent → Vec → Bl) (M : Ent) : Bool :=
  (vU e).all (fun v => (vK ++ vP).all (fun u => sOK e ((bl M v).add (bl M u))))

/-! ### the chain letters -/

def tn : Poly := [(1, [1])]
def tz : Poly := [(1, [0, 1]), (1, [])]
def tn1 : Poly := [(1, [1]), (1, [])]
def tm1 : Poly := [(1, [1]), (-1, [])]
def t1 : Poly := [(1, [])]
/-- the rows (1, own, other) → (L, p, y) of the chain letter `CL k` of S135Chain -/
def CT : Nat → List Poly
  | 0 => [tz ++ tn, [], tn1, [], tn1, [], [], pneg (mulF tn1 tz), []]
  | 1 => [tz, [], tn1, tn, tn1, [], pneg (mulF tn tz), pneg (mulF tn1 tz), []]
  | 2 => [tz ++ tn, [], tn1, [], tn1, [], pneg (mulF tn (tz ++ tn)), pneg (mulF tn1 (tz ++ tn)), pneg (mulF tn tn1)]
  | 3 => [tz, [], tn1, tn, tn1, [], mulF tn tn, pneg (mulF tn1 tz) ++ mulF tn tn1, mulF tn tn1]
  | 4 => [tz, [], t1, [], t1, [], pneg (mulF tn tz), pneg (mulF tn1 tz), pneg tn]
  | 5 => [tz, [], t1, [], t1, [], [], pneg (mulF tn1 tz) ++ tn, []]
  | 6 => [tz, [], pneg tm1, pneg tn, pneg tm1, [], mulF tn tz ++ pneg (mulF tn tn), pneg tz ++ pneg (mulF tn tm1), pneg (mulF tn tn)]
  | 7 => [tz, [], t1, [], t1, [], mulF tn tz, pneg tz ++ tn, tn]
  | _ => [tz ++ tn, [], t1, pneg tn, t1, [], mulF tn tz, pneg tz, []]
def ctG (k i : Nat) : Poly := (CT k).getD i []
/-- the U rows of a block with the columns cL, cp, cy (sy: the sign of y is changed) are the chain letter k, up to the sign of p -/
def tmpl (own oth cL cp cy : Nat) (sy : Bool) (M : Ent) (k : Nat) : Bool :=
  let sg := fun p : Poly => if sy then pneg p else p
  let xs3 := [(1, 0), (own, 1), (oth, 2)]
  xs3.all (fun q => same (entryP M q.1 cL) (ctG k q.2) && same (entryP M q.1 cy) (sg (ctG k (6 + q.2)))) &&
    (xs3.all (fun q => same (entryP M q.1 cp) (ctG k (3 + q.2))) || xs3.all (fun q => same (entryP M q.1 cp) (pneg (ctG k (3 + q.2)))))
def chK (M : Ent) : Bool := (List.range 9).any (tmpl 3 2 10 11 12 true M)
def chP (M : Ent) : Bool := (List.range 9).any (tmpl 2 3 14 13 15 false M)

/-- **the check of a rise letter** -/
def riseOK (e : Bool) (M : Ent) : Bool := !(isRise M) || (partG e M && partS e M &&
  (stU e blK M || (chK M && pairs e blK M)) && (stU e blP M || (chP M && pairs e blP M)))

end EL.S135
