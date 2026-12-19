/-
  Phase 12: C1U for the 34 classes certified by the chain decomposition (the 32 vertex classes and the 2 base4
  classes), on every actual path with W ≥ W* and every m (m = 0: `VxM0`, m ≥ 1: `VxClass`); and the remaining
  obligation of Phase 11 reduced to the first family (`remaining_hU14`).
-/
import EnzymeLoadingLean.VxCheck0
import EnzymeLoadingLean.VxCheck1
import EnzymeLoadingLean.VxCheck2
import EnzymeLoadingLean.VxCheck3
import EnzymeLoadingLean.VxCheck4
import EnzymeLoadingLean.VxCheck5
import EnzymeLoadingLean.VxCheck6
import EnzymeLoadingLean.VxCheck7
import EnzymeLoadingLean.VxCheck8
import EnzymeLoadingLean.VxCheck9
import EnzymeLoadingLean.VxCheck10
import EnzymeLoadingLean.VxCheck11
import EnzymeLoadingLean.VxCheck12
import EnzymeLoadingLean.VxCheck13
import EnzymeLoadingLean.VxCheck14
import EnzymeLoadingLean.VxCheck15
import EnzymeLoadingLean.VxCheck16
import EnzymeLoadingLean.VxD0m0
import EnzymeLoadingLean.VxD0m1
import EnzymeLoadingLean.VxD0m2
import EnzymeLoadingLean.VxD0m3
import EnzymeLoadingLean.VxD0m4
import EnzymeLoadingLean.ULowGAll

namespace EL.Vx
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov EL.ULowM EL.ULowDom EL.RemSet EL.ULowG

def vxList : List Nat := [172,177,178,181,186,188,193,194,197,216,219,220,223,229,232,233,236,252,256,260,267,268,272,276,283,297,300,301,303,309,310,313,316,322]

theorem c1u_172 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 172 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 172 (by norm_num) _ _ D0m0.ok_172
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 172 (by norm_num) _ _ Data0.ok_172

theorem c1u_177 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 177 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 177 (by norm_num) _ _ D0m0.ok_177
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 177 (by norm_num) _ _ Data0.ok_177

theorem c1u_178 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 178 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 178 (by norm_num) _ _ D0m0.ok_178
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 178 (by norm_num) _ _ Data1.ok_178

theorem c1u_181 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 181 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 181 (by norm_num) _ _ D0m0.ok_181
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 181 (by norm_num) _ _ Data1.ok_181

theorem c1u_186 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 186 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 186 (by norm_num) _ _ D0m0.ok_186
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 186 (by norm_num) _ _ Data2.ok_186

theorem c1u_188 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 188 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 188 (by norm_num) _ _ D0m0.ok_188
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 188 (by norm_num) _ _ Data2.ok_188

theorem c1u_193 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 193 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 193 (by norm_num) _ _ D0m0.ok_193
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 193 (by norm_num) _ _ Data3.ok_193

theorem c1u_194 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 194 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 194 (by norm_num) _ _ D0m1.ok_194
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 194 (by norm_num) _ _ Data3.ok_194

theorem c1u_197 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 197 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 197 (by norm_num) _ _ D0m1.ok_197
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 197 (by norm_num) _ _ Data4.ok_197

theorem c1u_216 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 216 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 216 (by norm_num) _ _ D0m1.ok_216
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 216 (by norm_num) _ _ Data4.ok_216

theorem c1u_219 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 219 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 219 (by norm_num) _ _ D0m1.ok_219
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 219 (by norm_num) _ _ Data5.ok_219

theorem c1u_220 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 220 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 220 (by norm_num) _ _ D0m1.ok_220
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 220 (by norm_num) _ _ Data5.ok_220

theorem c1u_223 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 223 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 223 (by norm_num) _ _ D0m1.ok_223
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 223 (by norm_num) _ _ Data6.ok_223

theorem c1u_229 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 229 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 229 (by norm_num) _ _ D0m1.ok_229
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 229 (by norm_num) _ _ Data6.ok_229

theorem c1u_232 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 232 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 232 (by norm_num) _ _ D0m2.ok_232
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 232 (by norm_num) _ _ Data7.ok_232

theorem c1u_233 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 233 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 233 (by norm_num) _ _ D0m2.ok_233
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 233 (by norm_num) _ _ Data7.ok_233

theorem c1u_236 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 236 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 236 (by norm_num) _ _ D0m2.ok_236
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 236 (by norm_num) _ _ Data8.ok_236

theorem c1u_252 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 252 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 252 (by norm_num) _ _ D0m2.ok_252
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 252 (by norm_num) _ _ Data8.ok_252

theorem c1u_256 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 256 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 256 (by norm_num) _ _ D0m2.ok_256
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 256 (by norm_num) _ _ Data9.ok_256

theorem c1u_260 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 260 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 260 (by norm_num) _ _ D0m2.ok_260
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 260 (by norm_num) _ _ Data9.ok_260

theorem c1u_267 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 267 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 267 (by norm_num) _ _ D0m2.ok_267
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 267 (by norm_num) _ _ Data10.ok_267

theorem c1u_268 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 268 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 268 (by norm_num) _ _ D0m3.ok_268
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 268 (by norm_num) _ _ Data10.ok_268

theorem c1u_272 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 272 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 272 (by norm_num) _ _ D0m3.ok_272
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 272 (by norm_num) _ _ Data11.ok_272

theorem c1u_276 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 276 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 276 (by norm_num) _ _ D0m3.ok_276
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 276 (by norm_num) _ _ Data11.ok_276

theorem c1u_283 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 283 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 283 (by norm_num) _ _ D0m3.ok_283
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 283 (by norm_num) _ _ Data12.ok_283

theorem c1u_297 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 297 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 297 (by norm_num) _ _ D0m3.ok_297
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 297 (by norm_num) _ _ Data12.ok_297

theorem c1u_300 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 300 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 300 (by norm_num) _ _ D0m3.ok_300
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 300 (by norm_num) _ _ Data13.ok_300

theorem c1u_301 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 301 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 301 (by norm_num) _ _ D0m3.ok_301
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 301 (by norm_num) _ _ Data13.ok_301

theorem c1u_303 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 303 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 303 (by norm_num) _ _ D0m4.ok_303
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 303 (by norm_num) _ _ Data14.ok_303

theorem c1u_309 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 309 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 309 (by norm_num) _ _ D0m4.ok_309
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 309 (by norm_num) _ _ Data14.ok_309

theorem c1u_310 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 310 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 310 (by norm_num) _ _ D0m4.ok_310
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 310 (by norm_num) _ _ Data15.ok_310

theorem c1u_313 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 313 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 313 (by norm_num) _ _ D0m4.ok_313
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 313 (by norm_num) _ _ Data15.ok_313

theorem c1u_316 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 316 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 316 (by norm_num) _ _ D0m4.ok_316
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 316 (by norm_num) _ _ Data16.ok_316

theorem c1u_322 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m 322 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 322 (by norm_num) _ _ D0m4.ok_322
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 322 (by norm_num) _ _ Data16.ok_322

/-- **C1U for the 34 chain-certified classes** (every m, real paths) -/
theorem C1U_vx34 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ u ∈ vxList, C1U n W m u := by
  intro u hu
  simp only [vxList, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c1u_172 n hn m W hW
  · exact c1u_177 n hn m W hW
  · exact c1u_178 n hn m W hW
  · exact c1u_181 n hn m W hW
  · exact c1u_186 n hn m W hW
  · exact c1u_188 n hn m W hW
  · exact c1u_193 n hn m W hW
  · exact c1u_194 n hn m W hW
  · exact c1u_197 n hn m W hW
  · exact c1u_216 n hn m W hW
  · exact c1u_219 n hn m W hW
  · exact c1u_220 n hn m W hW
  · exact c1u_223 n hn m W hW
  · exact c1u_229 n hn m W hW
  · exact c1u_232 n hn m W hW
  · exact c1u_233 n hn m W hW
  · exact c1u_236 n hn m W hW
  · exact c1u_252 n hn m W hW
  · exact c1u_256 n hn m W hW
  · exact c1u_260 n hn m W hW
  · exact c1u_267 n hn m W hW
  · exact c1u_268 n hn m W hW
  · exact c1u_272 n hn m W hW
  · exact c1u_276 n hn m W hW
  · exact c1u_283 n hn m W hW
  · exact c1u_297 n hn m W hW
  · exact c1u_300 n hn m W hW
  · exact c1u_301 n hn m W hW
  · exact c1u_303 n hn m W hW
  · exact c1u_309 n hn m W hW
  · exact c1u_310 n hn m W hW
  · exact c1u_313 n hn m W hW
  · exact c1u_316 n hn m W hW
  · exact c1u_322 n hn m W hW

theorem vertex_sub : ∀ u ∈ vertexIds, u ∈ vxList := by decide +kernel
theorem base4_sub : ∀ u ∈ Data.base4Ids, u ∈ vxList := by decide

/-- **the remaining obligation reduced to the first family**: every U class outside the first family (mode 4)
satisfies C1U on every integer path with W ≥ W*, for every m -/
theorem remaining_hU14 (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ)
    (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u := by
  have hn : ∀ t, 1 ≤ (fun t => (N t : ℝ)) t := fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t
  exact remaining_hU13 N hN m W hW (fun u hu => C1U_vx34 _ hn m W hW u (vertex_sub u hu))
    (fun _ u hu => C1U_vx34 _ hn m W hW u (base4_sub u hu))

end EL.Vx
