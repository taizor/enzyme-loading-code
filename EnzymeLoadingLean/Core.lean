/-
  All statements of `Statement.lean` are proved.
-/
import EnzymeLoadingLean.Sharp
import EnzymeLoadingLean.Applications
import EnzymeLoadingLean.Affinity
import EnzymeLoadingLean.Linear
import EnzymeLoadingLean.Rank
import EnzymeLoadingLean.Clamped

open EL.Gen

/-- **Corollary 6 of the paper** -/
theorem EL.Gen.Corollary6 : EL.Statement.C6 := fun n hn η hη => ⟨fun h => ⟨fun k x hs ha hl => aff_safe n hn η hη _ (by linarith) (by linarith) k x hs ha hl,
    fun lam hl => aff_unsafe n hn η hη h lam hl⟩,
  fun h lam hl k x hs ha hx => aff_safe n hn η hη (1 / lam) (one_div_pos.2 hl) (by have := one_div_pos.2 hl; linarith) k x hs ha (by rwa [one_div_one_div])⟩

/-- **the result of this development** -/
theorem EL.main : EL.Statement.All :=
  ⟨⟨fun _ _ _ _ _ _ A W hW => exists_state A W hW, fun _ _ _ T n ext hn h0 hext => ⟨path_forest T n ext hn h0 hext, path_forward T n ext hn h0 hext⟩⟩,
    fun n hn h => EL.Gen.Theorem5 n hn h, fun _ _ _ _ _ _ _ W hW h1 h2 h3 => EL.Gen.Theorem7 W hW h1 h2 h3, Theorem18, Theorem19, Theorem20, pv_word, Theorem21, TwoK.Theorem22, AllK.Theorem23, Theorem24, Theorem25,
    fun _ _ _ _ _ N w m L R h1 h2 h3 h4 h5 h6 => EL.Network.Theorem1 N w m L R h1 h2 h3 h4 h5 h6, fun _ _ _ _ _ _ _ h w hw => rank_cond h w hw, Theorem5_clamped, Crossover, Proposition4, Corollary6, Proposition11,
    fun _ _ _ _ _ _ _ W hW h => Theorem12 W hW h, fun _ _ _ _ _ _ _ W hW h => Theorem12_modules W hW h, fun _ _ _ _ _ _ _ _ _ β W hW h1 h2 h3 => Theorem12_forest β W hW h1 h2 h3,
    fun n hn => ⟨fun k x hs hf hl => fwd_safe n hn k x hs hl hf, fwd_unsafe n hn⟩, Theorem14, Proposition17, Corollary26, Corollary27⟩
