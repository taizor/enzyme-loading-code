# 実現可能性報告 Phase 07（位置領域の凸包・局所文字の完全導出・経路の構造的分解）

日付 2026-12-15。ブランチ lean-phase07（783d32af924d06b082482b9d9bd8e43ffaa2b781 から派生）。Lean 4.36.0、Mathlib v4.36.0（fc4f59e577fe）。公開版（v2.31、main、タグ、Zenodo）は変更していない。JMB への投稿は Lean 研究に依存させない。

## 1. 要約

- **A（最優先）:** H = Δ₁ − Δ₁ と [−1,1] = [0,1] − [0,1] を構成的に、任意長の平行移動 c = Σq_i を、A → B ⊆ C を、一般の多重アフィン頂点還元を証明した（`EL.Hull`）。実テンプレートのブロックアフィン性（κ を含む）と最終段の平行移動不変性は、全 398 単項式でカーネル検査した。
- **B:** 列テンプレートから局所文字を Lean で生成し（DB の値は使わない）、全 398 単項式・全頂点で保存文字 1,078 個と**双方向**に一致することをカーネルで確認した（`forward_coverage`, `reverse_coverage`, `letEq_sound`）。生成文字は生成元の錐に入る（`gen_inCone`）。
- **C:** 語・状態経路・水準列を定義し、Lemma S56 を全成分で検査し、閉語と開始開放語の分類を**任意長**で証明した（自動機械なし）。上昇は跳ね返りがなければ高々 1 つ。
- **D:** U001 と 44 件の U 部分が、明示した生成元テール（上昇生成元 × 最終列）の U 部分に一致することをカーネルで確認した。
- **未了:** S55 の接着補題（記号文字の評価写像）、外積代数との同型、水準 3c、個数 3,792 等の Lean での検査、E〜G の本体。S88、S151、Theorem 25 は未証明。

## 2. 到達水準

| 水準 | 内容 | 状態 |
|---|---|---|
| 1 | 証明書の不等式 | 継承PASS |
| 2 | 転記した文字の到達集合に対する (C1) | 継承PASS（U001 と 44 件） |
| 3a | 元の局所転送との対応 | 継承PASS |
| 3b | 全文字と hull vertex の被覆 | PARTIAL（文字の導出・照合・頂点 → 錐・語の分類は PASS。hull 内部の接着補題が残る） |
| 3c | 元の行列式展開との接続 | NOT-RUN |
| 4 | S88 | 未証明（U001 と 44 件のテール接続まで） |
| 5 | S151 | 未証明 |
| 6 | Theorem 25 | 未証明 |

## 3. 判定

### 位置

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| ROOT-POLYTOPE-DECOMPOSITION | PASS | `hex_eq_diff`, `seg_eq_diff` |
| POSITION-TRANSLATION | PASS | `form_translate`, `form_in_tri`, `kappa_translate`, `complex_translate` |
| POSITION-REGION-INCLUSION | PASS | `realizable_to_correlated`, `correlated_in_hull`（A = B = C は主張しない。X03） |
| TRANSLATION-INVARIANCE | PASS | 第 1・中間段は y − κ だけに依存（構成）、最終段は `last_translation`（100 単項式） |
| BLOCK-AFFINITY | PASS | `block_affine`（398 単項式。構造的な一般補題は未作成） |
| MULTIAFFINE-VERTEX-REDUCTION | PASS | `multiaffine_vertex` |
| POSITION-HULL-COVERAGE | PARTIAL | 頂点 → 錐は PASS。評価写像の接着補題が NOT-RUN |

### 文字

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| LOCAL-COLUMN-TEMPLATES | PASS | `formRow`, `cols` |
| LOCAL-MONOMIAL-COMPLETENESS | PARTIAL | 規則の直接実装で 153/145/100 個、順序はヒント 398 件と一致。網羅性の命題の形式証明はない |
| LOCAL-EXTERIOR-SOUNDNESS | PARTIAL | 符号は `wedgeSign` と全場合一致。ExteriorAlgebra／小行列式との同型は未証明 |
| LOCAL-LETTER-GENERATOR | PASS | `symLetter`, `vertexLetters` |
| TRANSFER-SIGN-ALIGNMENT | PASS | `sgn_eq_wedgeSign`, `msgn_eq_wedgeSign` |
| LETTER-DERIVATION-PILOT | PASS | 第 1 段全体と中間段 10 単項式で試行した後に全数 |
| DB-FORWARD-COVERAGE | PASS | `forward_coverage` |
| DB-REVERSE-COVERAGE | PASS | `reverse_coverage` |
| DB-SYMBOLIC-EQUALITY | PASS | `letEq_sound`（全 n, W で行列が一致） |
| HULL-TO-GENERATOR-CONNECTION | PARTIAL | `gen_inCone`（頂点）。hull 内部は接着補題待ち |
| LEMMA-S55-LOCAL | PASS | 局所文字の導出・照合・錐 |
| LEMMA-S55-FULL | PARTIAL | 接着補題 |

### 語と S88

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| WORD-DEFINITION | PASS | `StatePath`, `LevelSeq`, `levels_of_path` |
| LEVEL-TRANSITION-COVERAGE | PASS | `s56_first/mid/last`, `lo_up_pos`, `alph_ok` |
| CONNECTED-WORD-CLASSIFICATION | PASS | `closed_classification`, `open_classification`, `rise_unique`, `norise_level1` |
| S61-S62 | NOT-RUN | — |
| S82-DECOMPOSITION | PARTIAL | U 部分の抽出と 45 件の接続のみ |
| GENERATOR-TAIL-ALIGNMENT | PARTIAL | 144 / 33 は Lean。3,792 / 2,907 / 1,716 / 1,178 は Python 再計算のみ |
| U001-TAIL-CONNECTION | PASS | `U001_tail`, `U001_tail_eval`（mid-028 × last-168） |
| BATCH44-TAIL-CONNECTION | PASS | `batch44_tail` |
| LEVEL3B-COVERAGE | PARTIAL | §2 |
| LEVEL3C-DETERMINANT-LINK | NOT-RUN | — |

### 後続

| 判定項目 | 判定 |
|---|---|
| SIDED-FAMILY-REAL-APPLICATION | NOT-RUN |
| FACTORIZED-SF-CRITERION | NOT-RUN |
| KP-GENERAL-LEMMA | NOT-RUN |
| FIRST-FAMILY-READINESS | PARTIAL（テールの U 部分の抽出が使える。補償は未着手） |
| VERTEX-CHAIN-READINESS | PARTIAL（同上） |
| H1-READINESS | PARTIAL（`Wstar_mono` は継承。S55 は H1 を使っていない） |
| CASCADE-MODEL-DESIGN | PARTIAL（設計のみ。DESIGN_S151_JA.md §3'） |
| EXTERIOR-TRANSFER-READINESS | PARTIAL（局所文字は完了。大域の Cauchy–Binet は未着手） |

### 品質

| 判定項目 | 判定 |
|---|---|
| BASELINE-INTEGRITY | PASS（Phase 06 の 65 件を含む全テスト、v2.31 コード ZIP の SHA-256 f971dd7f…） |
| NEGATIVE-TESTS | PASS（新規の反証 13 件と受理 1 件、Python 照合 2 件） |
| AXIOM-AUDIT | PASS（210 宣言: 標準 3 公理 194、[propext] 7、[propext, Quot.sound] 4、なし 5。sorryAx・ofReduceBool なし） |
| FORMALIZATION-MAP-AUDIT | PASS |
| REPRODUCIBILITY | PASS（tests/run_phase07.sh） |
| RESOURCE-ASSESSMENT | PASS（§5） |
| PHASE08-READINESS | PASS |
| PHASE07-COMPLETE | PARTIAL（A〜D の中核は達成。接着補題、水準 3c、E〜G 本体は未了） |

## 4. テスト

- 既存 65 件を維持し、Phase 07 で次を追加した（refute7: 反証 13 件、positive7: 1 件、Python 照合 F7・F8）。
  - 位置: X01 六角形条件、X02 平行移動の符号、X03 A と C の取り違え、X04 重みの和 ≠ 1、X05 κ のアフィン性は成分ごとではない。
  - 文字: X06 一方向の照合、X07 生成されない文字、X11 担体列の欠落、X12 楔の符号の誤り、X13 因子 W の欠落、P7 損傷なしの写しは通る。
  - 語: X08 word_ratio の誤用（Z07）、X09 上昇の見落とし、X10 跳ね返りの見落とし。
  - F7: ヒントを凍結コードから再生成すると一致する。F8: 損傷したヒントは一致しない。
- U とテールの切れ目の誤り、第一族の誤用（C1）の負例は作っていない（NOT-RUN）。
- 結果は TEST_RESULTS.tsv（fail-closed）。

## 5. 性能（BENCHMARKS.tsv）

- 文字の全数生成と照合: 629 秒（単項式ごとに 1 定理、計 398 定理、F 95 秒・M0 241 秒・M1 114 秒・L 179 秒、ピーク 5.2 GB）。10 単項式や 50 単項式を 1 宣言にまとめるとカーネルの簡約キャッシュで 8 GB を超えた（exit 137。拒否とは数えない）。多項式は詰めた単項式で計算した。
- Hull 約 30 秒、Words 58 秒、Tails 57 秒、LetterGenCheck 40 秒。
- 3,792 等の個数の Python 再計算: 約 60 秒（Lean の外）。

## 6. Phase 08 の提案（クリティカルパス順）

1. **S55 の接着補題:** 詰めた多項式の評価を定義し、(i) 次数条件 ⇒ `BlockAffine`、(ii) 頂点代入の健全性を証明する。`multiaffine_vertex` と `gen_inCone` をつなぎ、LEMMA-S55-FULL と水準 3b を閉じる。
2. **個数の Lean 化と U 部分の分類:** 上昇生成元ごとに 1 定理で 4,752 個の積を計算し、3,792 / 2,907 / 1,716 / 1,178 を確認する。1,716 個を crude / sided / 証明書 / 頂点型 / 第一族に分ける。
3. **sided 族補題の実適用:** s_f を展開しない判定（因数分解した s_f）を作り、U049 を含む残りの U 部分を族ごとに閉じる。
4. **K/P 行の一般補題（S83）と第一族の補償。** 32 頂点型の鎖分解（`S64_eq` を再利用）。
5. **水準 3c:** 20 状態転送の積と行列式（Cauchy–Binet）の一致。CascadeModel の単一段の構成から始める。
6. **H1（S58〜S60）:** `Wstar_mono` を部分経路の Δβ, Δδ に適用する（S55 の中では使わない）。

## 7. 再現

```
lake exe cache get
python3 -I converter/lettergen_hints.py <review> EnzymeLoadingLean/LetterGenData.lean   # ヒント（信頼しない）
python3 -I converter/gen_lg_chunks.py .                                                # 単項式ごとの検査モジュール
bash tests/run_phase07.sh       # ビルド、公理監査（AxiomAudit3〜7）、テスト（fail-closed）
cat tests/phase07_progress.log
```
