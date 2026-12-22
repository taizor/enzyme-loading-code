-- Positive (Phase 29): after the re-triangulation of the parts that avoids the bad generators, the exceptional tails
-- of the class that rises at L - 2 are 1,560 (1,512 checked in U triangles, 48 coupled), and every part triangle
-- and part membership holds.
import EnzymeLoadingLean.S91UPieces
open EL.S91
set_option maxRecDepth 100000 in
example : ((List.range 144).map (fun r => (EL.S91UData.excH.getD r []).length)).sum = 1560 := by decide +kernel
example (s e : Nat) (hs : s < 28) (he : e < 33) : pmemOK s e = true := pmem_all s e hs he
example : (List.range EL.S91UData.ptris.length).all ptriOK = true := ptri_all
