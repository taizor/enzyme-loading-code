/-
  Phase 41: the open-start paths (Propositions S140 to S149), the definitions and the kernel checks.

  Reduction.  The supplement treats the open start in ten steps (three-variable starts, two-variable starts inside the
  extended closed path, chain facts, dead and alive rows after a rise, short paths).  Here one cone per level and cut is
  kept by the left rows of every word without a bounce.  With a = n₀, Π = Π_{1 ≤ u < s} (n_u + 1), B = (2 a + 1) Π - 1:
    level 1 (`CLH`):  the ratio y lies in the hexagon |y₁|, |y₂|, |y₁ + y₂| ≤ B, |y₁ - y₂| ≤ B + Π;
                      |c| + |D₂| ≤ D₁,  |p| + |Q₁| ≤ Q₂;
    level 2 (`CLO`):  |pt| ≤ kt, |kp| ≤ D kt (KU; PU mirrored),  |kt|, |pt| ≤ kp (KP),  D = B + 4 Π / (3 n_L + 4).
  The surplus 4 Π / (3 n_L + 4) pays for the terms of order 1/W of a rise.  The size bound is
    W + 1 ≥ n₀ M (3 n_L + 4) + M,   M = Π_{1 ≤ u < L} (n_u + 1),
  which the threshold W*(n', n₀, …, n_L) of Proposition S60 satisfies for every n' ≥ 1.
-/
import EnzymeLoadingLean.S140Def

namespace EL.S149
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.S98 EL.S140

/-- W = 7 a b (c + 1) - 1 + w: a middle letter of size c after the product b -/
def iWo : Poly := scaleT 7 (mulF (mulF iA iB) (cP 1 ++ iC)) ++ vw ++ cP (-1)
/-- W = a b (3 c + 4) + b - 1 + w: a last letter of size c -/
def iWl : Poly := mulF (mulF iA iB) (scaleT 3 iC ++ cP 4) ++ iB ++ vw ++ cP (-1)

/-- the check with a larger Kronecker box -/
def ptH (w : Poly) : Nat → Nat → Int := fun t j => evalZ (Xk 6 48) ((imgOf w t).getD j one)
def chkH (w : Poly) (e : KE) : Bool := (List.range 4).all (fun v => decide (dgV (imgOf w) e v < 6)) &&
  decide (nA (imgOf w) e < 2 ^ (48 - 1)) && kronOK 6 48 (evZ (ptH w) e)

/-- B = (2 a + 1) b - 1, Π = b before a tier of size c; B', Π' after it -/
def Bo : KE := De
def Eo : KE := .fac 3 [(1, [0, 1])]
def Bo' : KE := .fac 3 [(2, [1, 1, 1]), (2, [1, 1]), (1, [0, 1, 1]), (1, [0, 1]), (-1, [])]
def Eo' : KE := .fac 3 [(1, [0, 1, 1]), (1, [0, 1])]
def Wo : KE := .fac 3 [(1, [0, 0, 0, 1])]
/-- W D' = W B' + 4 a Π'² -/
def WD : KE := .add (.mul Wo Bo') (.mul (.fac 3 [(4, [1])]) (.mul Eo' Eo'))
/-- C = 3 c + 4 and C D = C B + 4 Π at the last cut -/
def Cc : KE := .fac 3 [(3, [0, 0, 1]), (4, [])]
def DL : KE := .add (.mul Cc Bo) (.fac 3 [(4, [0, 1])])

/-- |v| ≤ u for a check `chk` -/
def absC (chk : KE → Bool) (u v : KE) : Bool := chk (subE u v) && chk (.add u v)

/-- a functional is ≥ 0 on the level-1 cone (hexagon with B, E = Π) -/
def onH (chk : KE → Bool) (B E : KE) (φ : Nat → KE) : Bool :=
  absC chk (φ 1) (.mul B (φ 2)) && absC chk (φ 1) (.mul B (φ 3)) &&
  absC chk (φ 1) (subE (.mul B (φ 2)) (.mul E (φ 3))) && absC chk (φ 1) (subE (.mul E (φ 2)) (.mul B (φ 3))) &&
  absC chk (φ 5) (φ 6) && absC chk (φ 5) (φ 4) && absC chk (φ 9) (φ 8) && absC chk (φ 9) (φ 7)

def scl (D S : KE) (m u : Nat) : List Fnl := sgs.map (fun s => [(m, D), (u, .mul s S)])
def dia (D t : KE) : List Fnl := sgs.map (fun s => [(1, D), (2, s), (3, .mul s t)])
/-- the functionals of the level-1 cone, and of the level-2 cone (the bounds |kp| ≤ (D / S) lead separately) -/
def H1 (B D : KE) : List Fnl := scl B one' 1 2 ++ scl B one' 1 3 ++ dia B one' ++ dia D mone ++
  tri 5 6 4 one' one' one' ++ tri 9 8 7 one' one' one'
def O2 : List Fnl := duo 10 11 ++ duo 14 13 ++ duo 18 16 ++ duo 18 17
def O2k (D S : KE) : List Fnl := scl D S 10 12 ++ scl D S 14 15

/-- a start 0 → 1, B = 2 a, Π = 1 -/
def st1W (M : Ent) : Bool := blkZ 0 1 M ||
  (H1 Ds (.add Ds one')).all (fun ψ => chkG iWe (pullL 0 M ψ 0))
/-- a middle letter 1 → 1 and a rise 1 → 2 -/
def m11W (M : Ent) : Bool := blkZ 1 1 M ||
  (H1 Bo' (.add Bo' Eo')).all (fun ψ => onH (chkG iWo) Bo Eo (pullL 2 M ψ))
def m12W (M : Ent) : Bool := blkZ 1 2 M ||
  (O2.all (fun ψ => onH (chkG iWo) Bo Eo (pullL 2 M ψ)) && (O2k WD Wo).all (fun ψ => onH (chkH iWo) Bo Eo (pullL 2 M ψ)))
/-- a middle letter 2 → 2 (D = a + 1, W + 1 ≥ 2 (a + 2)(b + 1), the domain of S140) -/
def m22W (M : Ent) : Bool := blkZ 2 2 M || (O2 ++ O2k Dm' one').all (fun ψ => onR2G' (pullL 1 M ψ))
where
  onR2G' (φ : Nat → KE) : Bool := (tri 10 11 12 one' one' Dm ++ tri 14 13 15 one' one' Dm ++ tri 18 16 17 one' one' one').all
    (fun ψ => chkG iWm (ψ.foldr (fun q acc => .add (.mul q.2 (φ q.1)) acc) (cE 0)))
/-- a last letter from level 1 and from level 2 -/
def l1W (M : Ent) : Bool := onH (chkG iWe) Bo Eo (fun x => .fac 2 (entryP M x 19))
def l2W (M : Ent) : Bool := (tri 10 11 12 Cc Cc DL ++ tri 14 13 15 Cc Cc DL ++ tri 18 16 17 one' one' one').all
  (fun ψ => chkH iWl (pullR 2 M ψ 19))

end EL.S149
