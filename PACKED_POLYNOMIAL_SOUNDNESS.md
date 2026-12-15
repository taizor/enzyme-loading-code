# 詰め込み多項式（KPoly）の評価写像の健全性（Phase 08、優先度 A1・A2・A4）

対象ファイル: `EnzymeLoadingLean/KPolySem.lean`（新規。sorry なし、標準 3 公理のみ。`audit/AxiomAudit8.lean`）。

## 1. 表現

- `KPoly = List (Int × Nat)`。項 (c, k) の鍵 k は指数の 16 進表示 k = Σ_v e_v·16^v（v < 14 = `NV`）。
- 評価: `keyEval x k = ∏_{v<14} x v ^ dig k v`、`kEval x p = Σ c·keyEval x k`。
- 変数: 0 = n、1 = W、2 + 2i + j = y_{i,j}（i ≤ 3）、10・11 = κ、12・13 = 平行移動 t。

## 2. 繰り上がりなしの条件（A2）

- `noCarry a b`: すべての v < 14 で dig a v + dig b v < 16。
- `add_digits`: 繰り上がりがなければ dig (a + b) v = dig a v + dig b v。
- `keyEval_add`: noCarry a b のとき keyEval x (a + b) = keyEval x a · keyEval x b。
- `noCarry_of_tdeg`: 全次数 tdeg a + tdeg b ≤ 15 なら繰り上がりは起きない。
- 不変条件 `Good S d k`（k / 16^14 = 0、tdeg k ≤ d、出現変数が S に含まれる）と `PG S d p`（全ての鍵が Good）を定義した。
  - `good_add` と `PG_kmul` により、積の後も不変条件が保たれる。
  - 中間演算で繰り上がりが起きないことは、計算の記録ではなく、この構造的な不変条件で証明した。

## 3. 演算ごとの評価の保存（A1）

| 演算 | 評価の保存 | 不変条件の保存 |
|---|---|---|
| kmerge／padd | `kEval_kmerge`, `kEval_padd` | `PG_kmerge` |
| scal | `kEval_scal` | `PG_scal` |
| kneg | `kEval_kneg` | `PG_kneg` |
| vP（変数）／one | `kEval_vP`, `kEval_one` | `PG_vP`, `PG_one` |
| kmul | `kEval_kmul`（noCarry の下）、`kEval_kmul_of`（PG から） | `PG_kmul` |
| wpow | `wpow_sound` | — |
| unpack（n, W の単項式） | `kEval_unpack`（`NW` 鍵に対して） | — |

## 4. 代入 substPoly（A4）

- `substKey_num`、`substKey_sound`、`kEval_substPoly`: 割当 `AsgOK`（変数の重複なし、各値が n, W の鍵）の下で、代入後の評価 = 代入した点での評価。
- 割当てのない変数が残る場合は、代入結果は n, W だけの鍵にならない（負の試験 Y03）。重複した割当ては `AsgOK` を満たさない（Y02）。

## 5. 負の試験

| 試験 | 内容 | 結果 |
|---|---|---|
| Y01_carry | 鍵 15 + 1 = 16（x₀¹⁵·x₀ が x₁ になる）。noCarry なしの加法則は偽 | 反証が受理（PASS） |
| Y02_duplicate_ids | 同じ変数への 2 重割当ては AsgOK でない | PASS |
| Y03_unassigned_block | 割当てのないブロックの変数は残る | PASS |
| Q02_no_carry（正） | 7 + 8 では加法則が成り立つ | PASS |

## 6. 判定

- KPOLY-EVALUATION-SOUNDNESS: **PASS**
- PACKED-EXPONENT-SOUNDNESS: **PASS**
- SUBSTPOLY-EVALUATION-SOUNDNESS: **PASS**
