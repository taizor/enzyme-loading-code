# Enzyme Loading — 優先度8 / Lean 形式化 Phase 03 報告

日付: 2026-12-14。基準版は lean-phase02（63a3d0a）、作業ブランチは `lean-phase03` です。v2.31（main とタグ v2.31 = 3e68c6e、Zenodo）は変更していません。

**結論:**

- 中心となる成功条件は、奇数 T について達成しました。
  - 任意の長さの実際の経路と W ≥ W* から、Lean が次を証明しました（`region_and_G`）。
    - 領域変数がすべて 0 以上であること。
    - 11 個の制約 G がすべて 0 以上であること。
  - これを既存の証明書定理につなげました（`U001_odd_path`、`batch_odd_path`）。U001 と認証済みの 44 件では、G と領域についての仮定がなくなりました。
- 次のものは、まだ形式化していません。
  - 偶数 T。
  - 支持関数による上界（S64、S68、DIAG）。
  - 族補題の拡張。
- S88、S151、Theorem 25 の形式証明は、まだありません。

## 1. 台帳と再現性（Priority A）

### 件数の訂正（A1）

FORMALIZATION_MAP と DESIGN の件数を、実際の状態に合わせて書き直しました。

- 選定 50 件のうち、カーネルで認証したのは 44 件（704 ピース、Phase 01 の 1 件を含む）です。
- 未認証は 6 件（96 ピース）です。
- crude 族として判定した 11 件は、44 件の一部です（追加ではありません）。
- crude 族の 1,236 件は Python による探索の結果で、Lean で全件を判定したものではありません。
- s_f のデータを生成したのは 50 件で、その一致をカーネルで証明したのは 44 件（88 定理）です。

### 凍結データとの対応（A2）

`converter/check_frozen.py` で、次の鎖をたどって照合しました。50 件すべてで不一致はありませんでした。

- v2.31 のコード ZIP（SHA-256 f971dd7f…を固定）
- その中の `s88_cert.json.gz`（SHA-256 c60fb86c…）
- 選定したキー（すべて mode = base）
- Lean の U 部分データと乗数データ

これはハッシュによる原本の同一性と、Python による照合です。Lean による意味の対応を示すものではありません。カーネルで意味の対応を確かめたのは、U001（Phase 01 の命題と一致）だけです。

### 生成の決定性（A3）

- 重い 6 件は `selection/HEAVY.txt` に記録しました。
- converter と GenSf を再実行すると、Lean ファイルがすべて元とまったく同じに再生成されることを確認しました。
- `run_batch.sh` は、途中のブロックの失敗を最後の終了コードで隠さないようにしました。

### テスト実行の fail-closed 化（A4）

- 各テストに「期待する拒否理由」を記録し、それと一致した場合だけ PASS にしました。
- 次のものは、拒否とは数えず ERROR として扱います。
  - 構文エラー
  - import の失敗
  - 時間切れ
  - ハートビートの上限
  - メモリ不足
- PASS_NO_EVAL の経路はなくしました。

## 2. 解析的前提（Priority B）。詳細は ANALYTIC_PREMISES.tsv

### 一般補題（任意の経路長で証明）

- pr（区間の積）
- 重み付き接尾和の 1 段延長（Horner 型の漸化式）
- 望遠和（telescoping）
- Π = 1 + S0 + S1
- d_{m+1} = S0 + [m が偶数]
- c_i ≥ 1、d_i ≥ 1

### 閾値形式（任意の β、δ について）

- 二次の閾値形式 Q と、その最大根 W*。
- 形式の族の W* を、最大根のうち最大のものとして定義。
- W ≥ W* ならば Q ≥ 0。
- δ ≤ β ならば z ≥ β。

### Theorem 25 の形式

- β_i、δ_i の定義を、本文の式どおりに書きました。
- δ_i ≤ β_i を、すべての段 i ≤ L−1 について一般に証明しました。
- 奇数 T の最後の形式についても、δ_L ≤ β_L を証明しました。

### 奇数 T での一致と非負性

- 手で書き写した forms の β_{L−1}、δ_{L−1}、β_{L−2}、β_0、β_L、δ_L が、Theorem 25 の定義と一致することを、任意の長さについて証明しました。
- その上で、領域の非負性と G ≥ 0 を証明しました。

### Lemma S89 の前半（奇数 T）

z ≥ κ(a+1)Π′ + bc と z ≥ 6Π′ を証明しました。

### 未形式化

- 偶数 T の最後の形式（主形式と追加形式 Q_{L+1}）
- 不等式の厳密版（< の形）
- WBOUND（W ≥ X_t + 2Z_t + 2）
- X_t、Z_t の定義

## 3. 族補題（Priority C）

今回は、どれも実施していません（NOT-RUN）。解析的前提の閉鎖を優先したためです。

- sided 族の補題
- s_f を展開せずに判定する方式
- 乗数を使う族
- U049 の試験

族の分類（FAMILY_CLASSIFICATION.tsv）は、Phase 02 のまま変えていません。

## 4. 支持関数と最終定理の定義（Priority D、E）

- **支持関数（SupportFn.lean）:** h(u) = max_{v∈H} ⟨u, v⟩ を定義し、次の性質を証明しました。
  - 最大値が存在し、上界はどの元でも成り立つこと
  - 正の斉次性
  - 劣加法性
  - 鏡映による対称性
  - Lemma S64、S68、DIAG は、まだ形式化していません。
- **最終定理の定義（Network.lean）:** 次のものを Lean のコードとして試作しました。
  - 反応ネットワーク、化学量論行列、mass-action
  - 正の定常状態、ヤコビ行列、化学量論部分空間の次元 r
  - e_r(J)
  - StableSign（安定性の必要条件にすぎない、という定義を保っています）
  - 触媒としての loading
  - S151、S54、Theorem 25（奇数 T）の命題。証明はしておらず、Prop の定義として分けて記録しています。S54 は、鋭さを述べる量化の形をそのまま保っています。
  - 具体的なカスケードのモデル（CascadeModel のインスタンス）は、まだ作っていません。

## 5. 信頼性（Priority F）

- **ハートビート:** `maxHeartbeats 0` はなくなりました。照合用データを自然数で保存する形に変え、取り込みは 343 秒から 15 秒になりました。86 多項式の照合も、カーネルで再確認しました（274 秒）。
- **公理:** 新しい主要定理は、27 件が標準の 3 公理だけに依存し、1 件は公理に依存しません。sorry、native_decide、ofReduceBool は使っていません。
- **テスト:** 28 件すべて PASS でした。内訳は次のとおりです。
  - 拒否されるべきもの 20 件が、意図した理由（decide が偽を示す）で拒否された。
  - 型の段階で拒否されるべき 1 件（N1）が、拒否された。
  - 受理されるべき 5 件が受理された。このうち R1 と R2 は、仮定が本当に必要であることを示す反例の存在の証明。
  - Python 側の凍結データとの照合が 2 件（正しいデータは通り、壊したキーは拒否された）。
- **回帰:** Phase 01、02 の結果は保たれています（ビルドのエラーは 0）。

## 6. 判定

区分は PASS、PARTIAL、FAIL、NOT-RUN、継承 PASS です。

### 基盤・再現性

| 項目 | 判定 |
|---|---|
| BASELINE-INTEGRITY | PASS |
| FORMALIZATION-MAP-CORRECTION | PASS |
| FROZEN-CERTIFICATE-ALIGNMENT | PASS（ハッシュ固定と Python による照合） |
| DETERMINISTIC-BATCH-GENERATION | PASS |
| FAIL-CLOSED-TEST-RUNNER | PASS |

### 解析的前提

| 項目 | 判定 |
|---|---|
| REGION-NONNEGATIVITY | PARTIAL（奇数 T は PASS） |
| PATH-PRODUCT-SUM-LEMMAS | PARTIAL（X、Z は未定義） |
| THRESHOLD-DEFINITION | PARTIAL（偶数 T の最後の形式が未定義） |
| S113-WSTAR | PARTIAL（奇数 T は PASS） |
| S112-S113-LAST | PARTIAL |
| G11-NONNEGATIVITY | PARTIAL（奇数 T は PASS） |
| LEMMA-S89 | PARTIAL |
| C1-ANALYTIC-CONNECTION | PARTIAL（奇数 T は PASS。U001 と 44 件） |

### 数学的証明圧縮

| 項目 | 判定 |
|---|---|
| SIDED-FAMILY-LEMMA | NOT-RUN |
| FACTORIZED-SF-CRITERION | NOT-RUN |
| MULTIPLIER-FAMILY | NOT-RUN |
| FAMILY-ALIGNMENT | 継承 PASS（Phase 02） |
| HEAVY-CASE-PILOT | NOT-RUN |
| PERFORMANCE-ASSESSMENT | PASS |

### 支持関数と最終定理

| 項目 | 判定 |
|---|---|
| SUPPORT-FUNCTION-DEFINITION | PASS |
| SUPPORT-FUNCTION-GENERAL-LEMMAS | PASS |
| LEMMA-S64 | NOT-RUN |
| LEMMA-S68 | NOT-RUN |
| DIAG | NOT-RUN |
| S88-C1-CONNECTION | NOT-RUN |
| NETWORK-DEFINITIONS | PASS（試作） |
| S151-STATEMENT-DEFINITION | PARTIAL（奇数 T。モデルは未構成） |
| THEOREM25-STATEMENT-DEFINITION | PARTIAL（同上） |

### 最終監査

| 項目 | 判定 |
|---|---|
| FINITE-HEARTBEATS | PASS |
| NEGATIVE-TESTS | PASS |
| AXIOM-AUDIT | PASS |
| PHASE04-READINESS | PASS |
| PHASE03-COMPLETE | PARTIAL |

## 7. Phase 04 への提案（優先順）

1. **偶数 T の閾値形式を形式化する。**
   - 主形式と追加形式 Q_{L+1} を定義する。
   - δ ≤ β を示す。偶数 T の主形式については、計算の見通しが立っています。β − δ = G·n_L(n_{L−1} − 1) + n_L·n_{L−1}(2(n_{L−2}+1)f′ − 1) ≥ 0 です。
   - 偶数 T の forms（todd = false）との一致を証明する。
   - これで、領域の非負性と G ≥ 0 が両方のパリティで完成します。
2. **Lemma S64 と S68、DIAG を形式化する。**
   - 到達可能な集合 H_t の再帰的な構成と、Bellman 型の漸化式を作る。
   - ピースごとの上界 h_{L−2}(−s_U) ≤ bnd を示す。
   - これで、U001 について s_f − h_{L−2}(−s_U) ≥ 0、すなわち (C1) そのものに到達します。
3. **族補題を広げる。** sided 族（198 件）と、s_f を展開しない記号的な判定条件。
4. **X_t、Z_t と WBOUND を形式化する。** H1（S58〜S60）への準備です。
5. **CascadeModel を具体的に構成する。** 生成元からネットワークを作り、Cauchy–Binet による展開（本文 Theorem 1）につなげる道筋を作る。

JMB 投稿の可否は、Lean 研究に依存させません。
