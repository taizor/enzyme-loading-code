# 実現可能性報告 Phase 10 — S88 の残る非負性証明と低次元の証明圧縮（2026-12-16）

ブランチは lean-phase10（lean-phase09 の fce492e から派生）。v2.31、main、タグ、Zenodo は変更していない。

## 1. 要約

1. **U 部分の低次元緩和**
   - 実経路の切断で W + 1 ≥ 2bΠ + bcX（`W_link`）と、sided の支持関数上界（`h_sided`）を証明した。
   - これにより U 義務を、5 個の非負変数の係数検査に帰着した（健全性は `C1U_of_uLow`）。
2. **限定試験と一括適用**
   - 5 件の試験：U001 は不合格（44 件で認証済み）、U049 は合格、乗数ありの例は不合格。
   - その後、base 1,302 類をカーネルで全数検査した（1 類あたり約 0.34 秒）。
   - 新たに 1,289 類の C1U を得て、hU は 1,648 類 → 359 類に減った。
3. **一般文字への多重線形帰着（必須項目）**
   - 任意の 20×20 文字での classVal を定義し、次を証明した。
     - 多重線形性
     - 生成元語への帰着
     - 保存文字との一致
     - S55 の実位置文字への転送（`S88_letterAt`）
4. **未実施（NOT-RUN）**：split・base4、第 1 族の補償、vertex。
5. **変わらない点**
   - S88 は、hU の 359 類と hFF の 24 類を条件とする。
   - 論文の S88、S151、Theorem 25 には到達していない。

## 2. 判定一覧

| 項目 | 判定 | 根拠 |
|---|---|---|
| U-RELAXED-DOMAIN | PASS | `W_link`、`yU_nonneg`、XZ 関係 |
| U-RELAXATION-SOUNDNESS | PASS | `h_sided`、`toU_sound`、`uLow_sound` |
| U-LOW-DIMENSIONAL-CERTIFIER | PASS | `C1U_of_uLow`（`EL.S88Asm.C1U` に接続） |
| U001-REGRESSION | PASS | 低次元検査では不合格。`C1U_of_44` は維持 |
| U049-PILOT | PASS | 合格し、C1U を得た（M02） |
| U-PILOT-5 | PASS | `pilot_u`、M01 |
| PERFORMANCE-ASSESSMENT | PASS | 0.34 s/類。Phase 01 は 173、Phase 02 は 132、crude は 22、K/P は 0.8（BENCHMARKS.tsv） |
| CRUDE-FAMILY-COVERAGE | PASS | crude 1,212 類 |
| SIDED-FAMILY-COVERAGE | PASS | sided での追加 90 類 |
| U-CONE-REAL-APPLICATION | NOT-RUN | 低次元方式で代替した |
| FACTORIZED-SF-CRITERION | NOT-RUN | 同上 |
| BASE-C1U-COVERAGE | PARTIAL | 1,302 / 1,650（44 件を合わせ 1,333）。残り 317 |
| SPLIT-DOMAIN-COVERAGE | NOT-RUN | 低次元検査は不合格 |
| SPLIT-C1U | NOT-RUN | 同上 |
| BASE4-DOMAIN | NOT-RUN | 整数の大きさについての注記のみ（SPLIT_BASE4_AUDIT.md） |
| BASE4-C1U | NOT-RUN | 同上 |
| CLASSVAL-MULTILINEARITY | PASS | `lin_cone`、射影の線形性 |
| GENERATOR-CLASS-REDUCTION | PASS | `classValM_reduce` |
| S55-CLASSVAL-CONNECTION | PASS | `classValM_eq`、`S88_general`、`S88_letterAt` |
| LEVEL3B-COVERAGE | PASS | 生成元語 = 保存語（`gen_word`）、消える類（`rise_zero`、`last_zero`） |
| FIRST-FAMILY-MAP-240 | NOT-RUN | — |
| FIRST-FAMILY-ALIVE | NOT-RUN | — |
| FIRST-FAMILY-DEAD | NOT-RUN | — |
| FIRST-FAMILY-FREE-PART | NOT-RUN | — |
| FIRST-FAMILY-COMPENSATION-24 | NOT-RUN | — |
| VERTEX-CHAIN-LEMMA | NOT-RUN | — |
| VERTEX-STOP-COVERAGE | NOT-RUN | — |
| VERTEX-C1U-32 | NOT-RUN | — |
| HU-REMAINING | PARTIAL | `remaining_hU10`。残り 359 類（base 317、split 8、base4 2、vertex 32） |
| HFF-REMAINING | NOT-RUN | 24 類で変化なし |
| S88-STORED-TRANSFER | 継承PASS（条件付き） | `S88_assembly` |
| S88-GENERAL-TRANSFER | PASS（条件付き） | `S88_general`、`S88_letterAt`。条件は保存文字と同じ hU・hFF |
| LEVEL3C | NOT-RUN | — |
| S88-FULL | FAIL（未到達） | hU 359、hFF 24、水準 3c が残る |
| S151-FORMALIZATION | NOT-RUN | — |
| THEOREM25-FORMALIZATION | NOT-RUN | — |
| BASELINE-INTEGRITY | PASS | §5 |
| NEGATIVE-TESTS | PASS | 既存 106 件 + 新規 9 件（否定 6、肯定 3） |
| AXIOM-AUDIT | PASS | 430 宣言。標準 3 公理の部分集合のみ |
| FORMALIZATION-MAP-AUDIT | PASS | FORMALIZATION_MAP.tsv、S88_REMAINING_OBLIGATIONS.tsv |
| REPRODUCIBILITY | PASS | `bash tests/run_phase10.sh` |
| PHASE11-READINESS | PASS | §6 |
| PHASE10-COMPLETE | PARTIAL | 必須の A・B・E は完了。C は一部、D・F・G は未実施 |

## 3. 数え方の区別（44 件を二重に数えない）

| 区分 | 件数 |
|---|---|
| Python 分類（低次元で合格） | 1,302 |
| Lean の族所属（`uclsOK`） | 1,302 |
| Lean の C1U | 1,302 |
| 44 件との重複 | 13 |
| S88 に新たに接続 | 1,289 |
| 累計の C1U | 1,333（44 ∪ passList） |
| 非第 1 族の残り | 359（`#eval` による計測値。カーネル計数はメモリ不足のため実行しなかった） |

## 4. 新しい否定例と肯定例

**否定例**

| 番号 | 内容 | 対応する指示項目 |
|---|---|---|
| L01 | X ≤ 2Π−2 がないと、低次元領域への写像が違法になる | 違法な写像 |
| L02 | W_link がないと V < 0 になる | X/Z/μ の関係の欠落 |
| L03 | 乗数ありの類 0 は不合格 | 誤ったピース・族 |
| L04 | U001 は passList に入らない | U-ID の不一致 |
| L05 | 射影を省くと classVal と一致しない | 帰着での射影の欠落 |
| L06 | 錐の外の文字では帰着が成り立たない | — |

指示にある他の否定例は、まだ扱っていない。

- 指数範囲：PG S3 14 の前提のため、`toU_sound` の外にある。
- 次の 4 つは、対応する項目が NOT-RUN のため対象がない：split 領域の欠落、base4 条件の欠落、補償不足（Z08 として継承）、vertex の停止位置の欠落。

**肯定例**

- M01：pilot
- M02：U049 の C1U
- M03：転送定理の型

## 5. 基準の完全性

| 項目 | 値 |
|---|---|
| Phase 09 の ZIP | SHA-256 b8bbe7bd…2ae |
| v2.31 のコード ZIP | f971dd7f…f202 |
| 凍結文字 DB | 02911ba3…c0ca |
| main と v2.31 | 3e68c6e（変更なし） |

Phase 09 の宣言は変更していない。

## 6. Phase 11 の提案

**優先度**：S88 の残り（hU 359、hFF 24）を先に閉じる。H1 と水準 3c はその後に回す。

1. **base の 317 類**
   - 乗数付きの低次元検査を行う。乗数は Python で探し、カーネルで再検査する。
   - 対象：乗数あり 188 類、非 crude 129 類。
   - 計測値（0.34 s/類）から、計算量は小さいと見込む。
2. **split 8・base4 2**：部分領域を Lean の命題として書き出し、同じ検査器を部分領域ごとに使う。
3. **第 1 族 24・vertex 32**：補償の不等式と鎖補題。

その後、水準 3c（ネットワーク行列と Cauchy–Binet）に進む。

## 7. 再現

```
lake exe cache get
bash tests/run_phase10.sh
cat tests/phase10_progress.log
```
