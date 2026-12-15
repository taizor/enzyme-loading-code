# S55 接着補題の監査（Phase 08、優先度 A）

対象ファイル: `KPolySem.lean`、`LetterSem.lean`、`Glue.lean`、`MonoComplete.lean`（すべて新規。sorry なし、標準 3 公理のみ。`audit/AxiomAudit8.lean`）。

## 1. 連鎖と対応する宣言

| 段 | 内容 | 宣言 | 状態 |
|---|---|---|---|
| 実現可能 → 平行移動 | 実現可能な位置は、共通の平行移動で相関型になる | `EL.Hull.realizable_to_correlated`（Phase 07） | 継承PASS |
| 平行移動 → hull | 相関型の各ブロックは n·Δ₁ に入る | `EL.Hull.correlated_in_hull`（Phase 07） | 継承PASS |
| 平行移動の意味論 | 第 1・中間段の文字は y − κ にだけ依存する | `rLetter_shift`, `S55_translate` | PASS |
| 同（最終段） | 最終段は y₀..y₃ だけを動かし、κ は動かさない | `rLetter_last_shift`, `S55_translate_last` | PASS |
| hull → BlockAffine | 各ブロックの次数が 1 以下なので、文字行列はブロックごとにアフィン（κ を含む行列値） | `slot_degree`, `rMat_blockAffine` | PASS |
| BlockAffine → 頂点 | 多重アフィン関数の頂点還元 | `EL.Hull.multiaffine_vertex`（Phase 07） | 継承PASS |
| 頂点 → 代入 | 頂点での評価 = substPoly の評価 | `vertexLetter_eval`, `kEval_substPoly` | PASS |
| usedGroups の被覆 | 出現する全ての変数に割当てがある | `bounds_of_mon`, `allowed_var`（`vertex_inCone` の中で使用） | PASS |
| 頂点文字 → 錐 | 頂点文字は生成元の錐に入る | `vertex_inCone`（`gen_inCone` と 392 生成元を使用） | PASS |
| 錐の凸結合 | 錐は非負結合で閉じる | `inCone_add_smul`, `inCone_sum`, `convex_tri` | PASS |
| 局所 S55 | 上の合成 | `S55_local` | PASS |
| 語 | 局所の錐の積は語の錐に入る | `S55_word`（`word_inConeL`） | PASS |

## 2. 主定理の形

`S55_local`: t < 3、vl ∈ monomials t、1 ≤ n、2n − 1 ≤ W、x 0 = n、x 1 = W で、全てのスロット s ≤ 4（y₀..y₃ と κ）が n·Δ₁ に入るとき、実数の文字行列 `rMat t vl x` は、その段の生成元の行列 `mat (letterOf t g) n W` の錐に入る。

- `rMat` は詰め込み多項式の算法を実数で行ったものであり、DB の値は使わない。
- `symLetter_sem` により、記号文字の評価と一致する。

## 3. 残る接続

- **S55-NETWORK-LINK（NOT-RUN）**: `Hull.TierPos`（位置の型）からスロット変数 x への写像と、元のネットワーク行列（行列式の展開、水準 3c）への接続は作っていない。
  - 現在の主張はスロットごとの仮定（各ブロックが n·Δ₁ に入る）で述べており、`correlated_in_hull` の結論と同じ形である。
  - ただし、両者を 1 つの定理に合成する変換はまだ書いていない。
- 平行移動を含む語の版（`S55_word` に平行移動を入れたもの）は未作成。各文字は `S55_translate`／`S55_translate_last` で個別に扱える。

## 4. 負の試験

Y01（繰り上がり）、Y02（重複割当て）、Y03（割当てのないブロック）、Y04（ブロック内の 2 次項）、Y05（単項式の欠落）、Y08（外積の符号）。いずれも反証が受理された。

凸結合の和が 1 でない場合の負の試験は追加していない（NOT-RUN）。凸結合の和が 1 であることは `EL.Hull.IsConvexComb` の定義に含まれている。

## 5. 判定

| 判定項目 | 判定 |
|---|---|
| KPOLY-EVALUATION-SOUNDNESS | PASS |
| PACKED-EXPONENT-SOUNDNESS | PASS |
| BLOCKAFFINE-SEMANTIC-LINK | PASS |
| SUBSTPOLY-EVALUATION-SOUNDNESS | PASS |
| USED-GROUPS-COVERAGE | PASS |
| TRANSLATION-SEMANTIC-LINK | PASS |
| HULL-GLUE | PASS（スロット形の仮定まで。TierPos からの合成は NOT-RUN） |
| LOCAL-MONOMIAL-COMPLETENESS | PASS |
| LOCAL-MINOR-SEMANTICS | PARTIAL |
| S55-LOCAL | PASS |
| S55-NETWORK-LINK | NOT-RUN |
| S55-FULL | PARTIAL（局所・平行移動・語は PASS。ネットワーク行列への接続が残る） |

## 6. Phase 09 での追加（TierPos からの接続、A1）

対象: `EnzymeLoadingLean/TierLink.lean`

- `Blk`, `blkPos`, `slotVec`: 段の位置ブロック（形 T_k または複合体）を、局所単項式の各スロット（y₀..y₃）に選んで割り当てる。κ は変数 10, 11 に置く。最終段には κ ブロックがないので、変数 10, 11 は 0 とする。
- `S55_tier`（第 1 段・中間段）: 実現可能な位置 P と任意のスロット選択について、実際の位置での局所文字は生成元の錐に入る。
  - 平行移動 c は `realizable_to_correlated`、hull は `correlated_in_hull` から得る。
  - 平行移動は κ を含む全ての位置に掛ける（`S55_translate`）。
- `S55_tier_last`（最終段）: y₀..y₃ だけを平行移動する（`S55_translate_last`）。
- `S55_translated_word`: 段ごとに異なる平行移動を使い、任意長の語の積が語の錐に入ることを示した。
- 負例 Z01: 平行移動しなければ、実現可能な位置でも hull 条件は成り立たない（1 段、v₀ = (−1, 0) で κ = (−1, 0) ∉ Δ₁）。
- 局所テンプレートを元のネットワーク行列から導く部分は、別の義務として残る（水準 3c）。

| 判定項目 | 判定 |
|---|---|
| TIERPOS-SLOT-LINK | PASS |
| S55-TRANSLATED-WORD | PASS |
| S55-FULL | PARTIAL（ネットワーク行列への接続が残る） |
