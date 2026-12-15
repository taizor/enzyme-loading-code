# 位置領域の hull の監査（Phase 07、優先度 A）

原典は凍結 v2.31 の notes/POSITION_HULL_LEMMA.md と lib/letters.py。Lean ファイルは EnzymeLoadingLean/Hull.lean（一般部分）、LetterGen.lean・LGChunks/Defs.lean・LetterGenCheck.lean（実テンプレート上の部分）。公理は標準 3 つのみ（axiom_audit.log）。

## 1. 水準の区別（A7）

| 水準 | 内容 | 状態 |
|---|---|---|
| 1 | Δ₁、六角形 H、s·Δ₁ の定義 | PASS（`tri`, `hex`） |
| 2 | H = Δ₁ − Δ₁ と [−1,1] = [0,1] − [0,1] の集合等式（両方向、構成的） | PASS（`hex_eq_diff`, `seg_eq_diff`） |
| 3 | 任意長の段で、位置を共通の平行移動 c = Σq_i で nΔ₁ に入れる | PASS（`form_translate`, `form_in_tri`, `kappa_translate`, `complex_translate`） |
| 4 | 領域 A（実現可能）→ B（平行移動後の相関集合）、B ⊆ C（独立 hull） | PASS（`realizable_to_correlated`, `correlated_in_hull`, `realizable_in_hull`）。A = B = C は主張しない（C ⊄ B の反例は X03） |
| 5 | 一般の多重アフィン頂点還元（有限個のブロック、行列値を含む任意の加群値） | PASS（`multiaffine_vertex`） |
| 6 | 実テンプレートのブロックアフィン性（κ を含む）と最終段の平行移動不変性 | PASS（全 398 単項式でカーネル検査: `block_affine`, `last_translation`） |
| 7 | 頂点文字 → 生成元の錐 | PASS（`gen_inCone`。頂点の文字は保存文字と一致し、Phase 06 の `letter_inCone` に入る） |
| — | 6 と 5 を実位置の評価写像でつなぐ接着補題（記号文字の評価が BlockAffine であること、代入の健全性） | NOT-RUN（§5） |

## 2. 根多面体分解（A1）

- `hex_eq_diff`: v ∈ H ⇔ ∃ p, q ∈ Δ₁, v = p − q。正部分 v⁺ = (max(x,0), max(y,0)) と負部分 v⁻ を明示的に与える（`ppart`, `npart`, `ppart_tri`, `npart_tri`）。
- 頂点の検査を集合等式の代わりにしていない。両方向の包含を一般の点で証明した。
- `seg_eq_diff`: 第 1 段（経路 1 本）の [−1,1] = [0,1] − [0,1]。
- 負例 X01: 正方形 |x|,|y| ≤ 1 は Δ₁ − Δ₁ ではない（(1,1) が反例）。条件 |x + y| ≤ 1 は外せない。

## 3. 任意長の平行移動（A2）と領域（A3）

- 位置は y(T_k) = Σ_{i<k} v_i（`pos`）。v_i = p_i − q_i、c = Σ_{i<n} q_i とおくと、
  y(T_k) + c = Σ_{i<k} p_i + Σ_{k≤i<n} q_i ∈ nΔ₁（`form_translate`, `form_in_tri`）、κ + c = Σ p_i ∈ nΔ₁（`kappa_translate`）。
- 複合体は隣り合う形式の凸結合 y(T_k) + θ v_k で、θ = 1 − α（経路）または θ = α（P）。θ ∈ [0,1] のとき平行移動後に nΔ₁ に入る（`complex_translate`）。
- 領域: A = `Realizable`（全段 v_i ∈ H、θ_i ∈ [0,1]）、B = `Correlated`、C = `IndepHull`（各ブロック独立に nΔ₁）。A → B → C の包含のみを証明した。
- C の頂点で係数が負になる点は、誤符号の状態ではない。安全側（S151）と S54 は別に扱う（DESIGN_S151_JA.md）。
- 負例: X02（平行移動の符号を逆にすると nΔ₁ を出る）、X03（C ⊄ B）。

## 4. 平行移動不変性（A4）とブロックアフィン性（A5）

- 第 1 段と中間段: 形式の行は Pt + Σ_r (y_r − κ_r)(z_r − zP) なので、y − κ にしか依存しない（テンプレートの定義から直接。`dd`）。
- 最終段: 行は Pt − Pp + Σ_r y_r (z_r − zP)。位置を t だけ平行移動すると、すべての形式の行に Σ t_r (z_r − zP) が加わる。これは行の基底変換 Pt → Pt + w（Q′ = Q + Pp の後）で、最上位の楔を保つ。最終段の文字は FINAL への成分だけなので不変になる。これを全 100 個の最終段単項式で、平行移動した記号文字と元の文字が多項式として一致することとして検査した（`last_translation`、変数 12, 13 = t）。第 1 段・中間段と同じ扱いはしていない。
- ブロックアフィン性: 全 398 単項式の記号文字の各項で、各位置ブロック (y_{i,0}, y_{i,1}) と κ ブロックの次数がそれぞれ 1 以下（`block_affine`）。κ はすべての形式の行に現れるので、成分ごとには 2 次以上の項が出る（負例 X05: 2 つの形式行の Pp 係数の積は κ について 2 次）。それでも文字が κ について 1 次なのは、楔の交代性による（κ は階数 1 の基底変換 φ = id + w⊗Pt*）。ここでは成分の線形性ではなく、生成された楔の結果そのものを検査している。
- 構造的な証明（φ の多重線形性・交代性からの一般補題）は書いていない。有限の単項式族すべてで計算により確認したので、この族については厳密。

## 5. 頂点還元と生成元への接続（A6）

- `multiaffine_vertex`: 関数 f が各ブロックでアフィン（`BlockAffine`: 和が 1 の重みで凸結合を保つ）で、ブロック j < k の値が V_j の凸結合なら、f(x) は「ブロック < k を頂点に置いた点での f の値」の凸結合（係数 ≥ 0、和 1、積の重み）。ブロック数は任意、空ブロック（k = 0）を含む。値は任意の ℝ 加群（20×20 行列を含む）。
- 頂点: 第 1 段は {0, n}、ほかは {(0,0), (n,0), (0,n)}（`corners`）。
- 頂点の文字は保存文字と一致し（`forward_coverage`, `letEq_sound`）、生成元の錐に入る（`gen_inCone`）。錐は非負結合で閉じているので、凸結合も錐に入る。
- **未了（NOT-RUN）:** 記号文字（KPoly）を実数位置で評価する写像を定義し、(i) 次数条件から `BlockAffine` を導く補題、(ii) 頂点代入の健全性（`substPoly` の評価 = 頂点での評価）を証明すること。これで「hull 内の任意の位置での文字が錐に入る」が Lean で閉じる。計算部分（6, 7）はすべて済んでいる。
- 負例 X04: 重みの和が 1 でないと還元は成り立たない。

## 6. 判定

| 判定項目 | 判定 |
|---|---|
| ROOT-POLYTOPE-DECOMPOSITION | PASS |
| POSITION-TRANSLATION | PASS |
| POSITION-REGION-INCLUSION | PASS（A → B ⊆ C。等号は主張しない） |
| TRANSLATION-INVARIANCE | PASS（第 1・中間段は構成から、最終段は 100 単項式のカーネル検査） |
| BLOCK-AFFINITY | PASS（398 単項式のカーネル検査。構造的な一般補題は未作成） |
| MULTIAFFINE-VERTEX-REDUCTION | PASS |
| POSITION-HULL-COVERAGE | PARTIAL（頂点 → 錐は PASS。評価写像の接着補題が NOT-RUN） |
