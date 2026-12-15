# 実現可能性報告 Phase 08（S55 の接着と S88 テールの完全被覆）

- 日付: 2026-12-15
- ブランチ: lean-phase08（ea04d76f4cebaafc741a9a8c96c12ad4b4ad8d0f から派生）
- 環境: Lean 4.36.0、Mathlib v4.36.0（fc4f59e577fe）
- 公開版（v2.31、main とタグ = 3e68c6e、Zenodo）は変更していない。JMB への投稿は Lean 研究に依存させない。

## 1. 要約

- **A（最優先、S55 の接着）:** 主要部分を証明した。
  - 詰め込み多項式の評価写像と、繰り上がりのないこと（構造的不変条件による）。
  - 記号文字 = 実文字。
  - ブロックアフィン性（κ を含む行列値）。
  - 頂点代入と usedGroups の被覆。
  - 全段の平行移動。
  - これらを合成して `S55_local`、`S55_translate`、`S55_translate_last`、`S55_word` を得た。
  - 位置の型 TierPos からの合成と、ネットワーク行列への接続（水準 3c）は残る。
- **B:** 局所単項式の網羅性を証明した（`monomials_complete`、反復と 5 列で 0）。小行列式・外積代数との同型は未了。
- **C:** 全 4,752 対の写像をカーネルで検査し、次の個数と意味論の同値（テール・U）を得た。
  - 3,792 非零、2,907 テール、1,716 U、1,178 K = P 鏡像。
  - 族分割 1,650 / 8 / 2 / 32 / 24 は、ラベルを信用しない形で個数を検査した。
- **D:** 分解の一部（`tail_sem` と U／K／P の類）のみ。S82 の命題そのものと接頭辞の網羅は未了。
- **E〜H:** すべて NOT-RUN。

## 2. 到達水準

| 水準 | 内容 | 状態 |
|---|---|---|
| 1 | 証明書の不等式 | 継承PASS |
| 2 | 転記した文字の到達集合に対する (C1) | 継承PASS（U001 と 44 件） |
| 3a | 元の局所転送との対応 | 継承PASS |
| 3b | 全文字と hull vertex の被覆 | PARTIAL（S55 局所・平行移動・語、テール被覆は PASS。接頭辞の網羅と TierPos からの合成が残る） |
| 3c | 元の行列式展開との接続 | NOT-RUN |
| 4 | S88 | 未証明（被覆は PASS、非負性は 44 件のみ） |
| 5 | S151 | 未証明 |
| 6 | Theorem 25 | 未証明 |

## 3. 判定

### S55

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| KPOLY-EVALUATION-SOUNDNESS | PASS | `kEval_kmerge`, `kEval_scal`, `kEval_kneg`, `kEval_vP`, `kEval_kmul`, `wpow_sound`, `kEval_unpack` |
| PACKED-EXPONENT-SOUNDNESS | PASS | `noCarry`, `keyEval_add`, `good_add`, `PG_kmul`（Y01） |
| BLOCKAFFINE-SEMANTIC-LINK | PASS | `slot_degree`, `rMat_blockAffine` |
| SUBSTPOLY-EVALUATION-SOUNDNESS | PASS | `substKey_sound`, `kEval_substPoly`（Y02, Y03） |
| USED-GROUPS-COVERAGE | PASS | `bounds_of_mon`, `allowed_var`（`vertex_inCone` の中で使用） |
| TRANSLATION-SEMANTIC-LINK | PASS | `rLetter_shift`, `rLetter_last_shift`, `S55_translate`, `S55_translate_last` |
| HULL-GLUE | PASS | `S55_local`（スロット形の仮定。TierPos からの合成は未作成） |
| LOCAL-MONOMIAL-COMPLETENESS | PASS | `monomials_complete`, `law_repeat_zero`, `law_five_zero` |
| LOCAL-MINOR-SEMANTICS | PARTIAL | 評価・交代性・次数は PASS。小行列式・外積代数は NOT-RUN |
| S55-LOCAL | PASS | `S55_local`, `S55_word` |
| S55-FULL | PARTIAL | ネットワーク行列への接続（S55-NETWORK-LINK）が NOT-RUN |

### S88 の被覆

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| TAIL-PAIR-COVERAGE-4752 | PASS | `rows_0..17`, `tail_sem` |
| NONZERO-PRODUCTS-3792 | PASS | `nonzero_count`, `tail_zero_iff` |
| DISTINCT-TAILS-2907 | PASS | `classes_*`, `sorted_cls`, `tail_eq_iff` |
| NONZERO-U-PARTS-1716 | PASS | `uses_u`, `sorted_u`, `U_eq_iff` |
| KP-ROWS-1178 | PASS | `uses_k`, `uses_p`, `sorted_k`（↔ 定理は未作成） |
| U-FAMILY-PARTITION | PARTIAL | `TailPart.partition`（ラベルの正しさは未証明） |
| FIRST-FAMILY-TAIL-MAP | PARTIAL | 補償型 24 類 → 24 テール（`firstfam_tails`）。種類による 240 テールは NOT-RUN |
| PREFIX-CLASS-COMPLETENESS | NOT-RUN | — |
| S82-DECOMPOSITION | PARTIAL | `tail_sem` と U／K／P の類。命題は未記述 |
| U001-FULL-TAIL-CONNECTION | PARTIAL | Phase 07 の明示テール + `U_eq_iff`（合成定理は未作成） |
| BATCH44-FULL-TAIL-CONNECTION | PARTIAL | 同上（44 件は全て base 類） |
| LEVEL3B-COVERAGE | PARTIAL | 接頭辞の網羅が残る |

### 圧縮（E〜G）

次の 9 項目はすべて **NOT-RUN** である。

- SIDED-FAMILY-REAL-APPLICATION
- FACTORIZED-SF-CRITERION
- U049-PILOT
- SPLIT-DOMAIN-COVERAGE
- BASE4-DOMAIN
- KP-GENERAL-LEMMA
- KP-CERTIFICATE-PILOT
- FIRST-FAMILY-COMPENSATION
- VERTEX-CHAIN-LEMMA

### 上位

| 判定項目 | 判定 |
|---|---|
| LEVEL3C-DETERMINANT-LINK | NOT-RUN |
| H1-READINESS | PARTIAL（S55 の証明は H1 を使わないので循環はない。H1 の一般転送は未着手） |
| S61-S62 | NOT-RUN |
| S88-FORMALIZATION | PARTIAL（被覆のみ） |
| S151-FORMALIZATION | NOT-RUN |
| THEOREM25-FORMALIZATION | NOT-RUN |

### 品質

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| BASELINE-INTEGRITY | PASS | main = v2.31 = 3e68c6e（リモートで確認）、lean-phase07 = ea04d76 |
| NEGATIVE-TESTS | PASS | 93 件すべて PASS（refute8 に 9 件、positive8 に 3 件を追加） |
| AXIOM-AUDIT | PASS | 268 宣言。標準 3 公理以内で、sorryAx・ofReduceBool・独自公理は 0 |
| FORMALIZATION-MAP-AUDIT | PASS | 台帳を更新し、「45 件」の表現を訂正した（§4） |
| REPRODUCIBILITY | PASS | `tests/run_phase08.sh` が全体で PASS（ビルド、監査、試験） |
| RESOURCE-ASSESSMENT | PASS | 最大常駐メモリ約 5.2 GB。最長の単一モジュールは 146 秒 |
| PHASE09-READINESS | PASS | §6 |
| PHASE08-COMPLETE | PARTIAL | A は大部分、C は個数と写像。B2、C4 の意味、D は残る |

## 4. 表現の訂正（C5）

- 証明書付きの相異なる U 部分は 44 件である。
  - U001 はその 1 つである。
  - 粗い族に属するのは、そのうち 11 件である。
- 44 件はすべて base の類に属する。
- 証明書のない base の類は 1,606 件である。

## 5. 検査

- ビルド、公理監査、試験は `tests/run_phase08.sh` で 1 プロセスずつ実行し、全体で PASS した。結果は KERNEL_VERIFICATION_LOG.txt と TEST_RESULTS.tsv にある。
- 試験 93 件の内訳（判定の型別）: decide-false 20、type-error 1、反証の受理 50、Lean の受理 14、Python 照合 8。
- 試験の内訳:
  - 従来の 81 件
  - refute8 の 9 件: Y01 繰り上がり、Y02 重複割当て、Y03 割当てのないブロック、Y04 ブロック内の 2 次項、Y05 単項式の欠落、Y06 テールの切断位置、Y07 U 類の欠落、Y08 外積の符号、Y09 第 1 族への base 経路の誤用
  - positive8 の 3 件
- K/P 補償の不足の負の試験は、補償を形式化していないため NOT-RUN。

## 6. Phase 09 への提案

依存関係から見ると、次の 2 つは独立している。

- S88 の残る非負性（族ごとの補題）。
- 水準 3c／H1（S55 の局所部分は完了）。

測定した資源では、どちらも 1 モジュール 3 分以内・5.2 GB に収まる見込みである。

**推奨は、S88 の非負性を先に進めることである。** 優先順位は次のとおり。

1. K/P の一般下界 E_K（1,178 行を 1 つの補題で処理できる）。
2. base の 1,606 件に対する族補題（sided／factorized s_f、まず U049 で試験）。
3. split 8 件と base4 2 件。
4. vertex 32 件と第 1 族 24 件。

理由は 2 つある。
- テールの写像が完成したので、残りは多項式の係数検査を族単位にまとめる作業になり、見積もりやすい。
- 水準 3c は CascadeModel の構成を新たに要し、規模の見積もりが大きい。

水準 3c は、S88 の K/P 補題の後に始めることを提案する。
