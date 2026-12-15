# 実現可能性報告 Phase 09（S82 の構造分解・K/P 非負性・U 部分の接続）

- 日付: 2026-12-15
- ブランチ: lean-phase09（5dec31aee2e6aa11273d83b369c0c37e48fa08df から派生）
- 環境: Lean 4.36.0、Mathlib v4.36.0（fc4f59e577fe）
- 公開版（v2.31、main とタグ = 3e68c6e、Zenodo）は変更していない。JMB への投稿は Lean 研究に依存させない。

## 1. 要約

中核の成功条件（S82 の構造分解と、実際の prefix に対する K/P の一般下界）を満たした。

- **A1**: TierPos から局所 S55 への接続と、段ごとに異なる平行移動を持つ語の版を証明した。
- **A2**: 全ての保存文字を水準 1 の形で分類した（カーネル）。prefix の不変条件として、f ∈ {0, 1}、箱、`Horig`、K/P 三つ組を示した。
- **A3**: S82 として、類の値 = U 項 + K 項 + P 項 と、U 項の形 f(s_f + s·y) を証明した。
- **A4**: K 行の意味論的同値と、P 行の鏡映対応を証明した。
- **A5**: 44 件を 44 個の異なる U 類に対応させ、実経路での U 項 ≥ 0 を示した。
- **B**:
  - 運搬文字の漸化式と、alive / dormant の不変条件を作った。
  - 下界 ΛE − |s_c| ≥ E − |s_c| ≥ 0 を、実際の prefix に対して証明した。P 側は鏡映による移送である。
  - 1,178 個の K 類を 4 変数の係数検査で全数認証した（約 15 分、5.2 GB）。
  - W ≥ W* の全経路・全語・全 4,752 対で、K 寄与と P 寄与は ≥ 0 である。
- **G**: S88 を 20 状態転送の上で条件付きに統合した。残りを Lean の命題として固定した。
  - (hU): U 類 1,648 個の (C1)
  - (hFF): 第 1 族 24 個
- **C〜F**（族補題、U049、split・base4、補償、vertex）: NOT-RUN。

## 2. 到達水準

| 水準 | 状態 |
|---|---|
| 1, 2, 3a | 継承PASS |
| 3b | PARTIAL（文字・位置・prefix・テールは被覆した。一般の文字への多重線形帰着が残る） |
| 3c | NOT-RUN |
| 4（S88） | 条件付き。K/P 項は全行、U 項は 44 類 |
| 5, 6 | 未証明 |

## 3. 判定

### S55・S82・完全被覆

| 判定項目 | 判定 |
|---|---|
| TIERPOS-SLOT-LINK | PASS |
| S55-TRANSLATED-WORD | PASS |
| PREFIX-CLASS-COMPLETENESS | PASS |
| KP-SEMANTIC-IFF | PASS |
| S82-DECOMPOSITION | PASS（保存文字の語、20 状態転送の水準） |
| BATCH44-U-ALIGNMENT | PASS |
| BATCH44-U-CONTRIBUTION | PASS |
| LEVEL3B-COVERAGE | PARTIAL |

### K/P 非負性

| 判定項目 | 判定 |
|---|---|
| KP-STATE-RECURRENCE | PASS |
| KP-ALIVE-DEAD-CLASSIFICATION | PASS |
| KP-GENERAL-LOWER-BOUND | PASS |
| KP-MIRROR-TRANSFER | PASS |
| KP-FREE-PART-CASE | PASS |
| KP-NONNEGATIVITY-SOUNDNESS | PASS |
| KP-CERTIFICATE-PILOT | PASS |
| KP-COVERAGE-1178 | PASS（K 類を独立に 1,178 件、P は鏡映で移送） |

### U 部分の証明圧縮

| 判定項目 | 判定 |
|---|---|
| U-CONE-REAL-APPLICATION | NOT-RUN |
| CRUDE-FAMILY-APPLICATION | NOT-RUN |
| SIDED-FAMILY-APPLICATION | NOT-RUN |
| FACTORIZED-SF-CRITERION | NOT-RUN |
| U049-PILOT | NOT-RUN |
| BASE-U-COVERAGE | PARTIAL（44 / 1,650） |
| SPLIT-DOMAIN-COVERAGE | NOT-RUN |
| BASE4-DOMAIN | NOT-RUN |
| SPLIT-BASE4-CERTIFICATION | NOT-RUN |

### 補償と vertex

次の 8 項目はすべて **NOT-RUN** である（FIRST-FAMILY-MAP-240 は補償型 24 類について Phase 08 の PARTIAL を継承する）。

- FIRST-FAMILY-MAP-240
- FIRST-FAMILY-ALIVE
- FIRST-FAMILY-DEAD
- FIRST-FAMILY-FREE-PART
- FIRST-FAMILY-COMPENSATION-24
- VERTEX-CHAIN-LEMMA
- VERTEX-STOP-COVERAGE
- VERTEX-CERTIFICATION-32

### 統合・上位定理

| 判定項目 | 判定 |
|---|---|
| S88-CONDITIONAL-ASSEMBLY | PASS |
| S88-REMAINING-OBLIGATIONS | PASS（義務を命題として固定した） |
| S88-TRANSFER-FORMALIZATION | PARTIAL |
| S55-FULL | PARTIAL |
| LEVEL3C | NOT-RUN |
| H1 | NOT-RUN |
| S151-FORMALIZATION | NOT-RUN |
| THEOREM25-FORMALIZATION | NOT-RUN |

### 品質

| 判定項目 | 判定 | 根拠 |
|---|---|---|
| BASELINE-INTEGRITY | PASS | main = v2.31 = 3e68c6e、lean-phase08 = 5dec31a |
| NEGATIVE-TESTS | PASS | 106 件すべて PASS（refute9 に 10 件、positive9 に 3 件を追加） |
| AXIOM-AUDIT | PASS | 323 宣言（新規 55）。標準 3 公理以内、不正 0 |
| FORMALIZATION-MAP-AUDIT | PASS | 台帳 7 行を追加 |
| REPRODUCIBILITY | PASS | `tests/run_phase09.sh` が全体で PASS（ビルド、監査、試験） |
| RESOURCE-ASSESSMENT | PASS | 最大 5.3 GB。K 行 1 行あたり約 0.8 秒 |
| PHASE10-READINESS | PASS | §6 |
| PHASE09-COMPLETE | PARTIAL | 必須範囲 A・B と統合 G は完了。C〜F は未実施 |

## 4. 数学的な注意

- K/P の係数検査には、v2.31 の 7 変数の領域とは別の、粗い 4 変数の緩和領域を使った。
  - 領域: b, c ≥ 1、μ ≥ 7、(μ + 1)(bc + 2b − 2) + 2bc ≤ 2(W − μ)。
  - この領域は Lemma S89 から Lean で導いたので、仮定を増やしていない。
- S82 と統合定理の範囲は、20 状態転送の上の保存文字（頂点文字）からなる語である。一般の位置の文字は S55 で生成元の錐に入るが、類の値の多重線形性による帰着は形式化していない。
- 第 1 族では (C1) 単独が成り立たないことを、S88 の反例と混同していない。統合定理では、仮定 (hFF) として別に扱っている。

## 5. 検査

- ビルド、公理監査、試験を `tests/run_phase09.sh` で 1 プロセスずつ実行し、全体で PASS した。結果は KERNEL_VERIFICATION_LOG.txt と TEST_RESULTS.tsv にある。
- 試験 106 件の判定の型別内訳: decide-false 20、type-error 1、反証の受理 60、Lean の受理 17、Python 照合 8。
- 新しい負例は次の 10 件である。

| 試験 | 内容 |
|---|---|
| Z01 | 平行移動なしでは hull 条件が成り立たない（TierPos とスロット） |
| Z02 | f = 0 の最初の文字が存在する（比を当てはめてはならない） |
| Z03 | 鏡映なしの P 行は K 行と一致しない |
| Z04 | K 類番号の誤り |
| Z05 | k₁ ≥ 0 の欠落 |
| Z06 | Λ ≥ 1 の欠落 |
| Z07 | E − \|s_c\| ≥ 0 の欠落 |
| Z08 | 補償量の不足（K/P ≥ 0 だけでは補償にならない） |
| Z09 | split・base4 への base 領域の誤適用 |
| Z10 | 単一変数文字の形の取り違え |

- vertex の停止位置の欠落についての負例は NOT-RUN（vertex を形式化していないため）。

## 6. Phase 10 への提案

**推奨: S88 の残りを先に閉じる。** 水準 3c と H1 は後に回す。

理由は次の 3 点である。

- K/P はすべて閉じた。残る義務は、統合定理の仮定として、命題の形で正確に固定されている。
  - (hU): U 類 1,648 個
  - (hFF): 第 1 族 24 個
- K/P 行では、緩和領域への写像で、1 行あたり約 0.8 秒・5.2 GB の全数検査ができた。同じ低次元化を U 部分に移せるかを、5 件程度で先に試すのが最も費用対効果が高い。試験の候補は U049 と、crude 族・乗数あり・split の代表である。
  - U 部分では、8 片の支持関数上界との組合せが必要になる。
- 水準 3c（CascadeModel、Cauchy–Binet）は、新しい構成の規模が大きく見積もりにくい。S88 の義務が減ってから着手する方が、手戻りが少ない。

順序の案は次のとおり。

1. U 部分の低次元方式の試行（U049 を含む）。
2. base 族への一括適用。
3. split・base4。
4. 第 1 族の補償（U の下界 + 今回の K/P の下界）。
5. vertex の鎖補題。
6. 一般の文字への多重線形帰着。

その後に、水準 3c と H1 に進む。
