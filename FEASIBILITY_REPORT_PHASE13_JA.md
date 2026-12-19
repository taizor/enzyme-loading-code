# Phase 13 報告（優先度8 Lean 形式化、2026-12-19）

## 1. 結論

- 第 1 族 24 類（補償型のテール 24 個）の非負性を Lean で証明した（`EL.FF.hFF_proved`）。
  - 実経路（大きさ ≥ 1 の実数）、W ≥ W*、すべての m（m = 0 を含む）、すべての単一変数の前置部について成り立つ。
- これで S88 の統合定理（`EL.S88Asm.S88_assembly`）の仮定はすべて閉じた。
  - 整数経路（大きさ N_t ≥ 1 の整数）、W ≥ W* で、L − 1 で立ち上がるすべての類が、すべての単一変数の前置部に対して非負になる（`EL.FF.S88_full`、仮定なし）。
  - 整数経路という条件は split 8 類（Phase 11 継続分）から来ている。
- 到達水準：保存された文字の 20 状態の転送について S88 が完成した（水準 4 の転送版）。網の行列式への接続（水準 3c）と H1 は未着手。
- 使用した公理は標準 3 公理（propext、Classical.choice、Quot.sound）だけである。sorry、admit、独自公理、native_decide、ofReduceBool は使っていない。

## 2. 数学的な構成

### 2.1 前置部の分類（FFDead.lean、`pre_class`）

- 文字の K/P への作用（Phase 09 の midHint の形 0〜3）：C0 は K と P を運ぶ、C1 は K に入り P を消す、FC は P に入り K を消す、X と uT は両方を消す。
- 死んだ語の到達集合 H_d を次で定義した。
  - H_d,0 = 死んだ初手点 3 個 (0, 0)、(n₀, −n₀)、(−n₀, n₀)。
  - H_d,t+1 = C0 文字（写像 0、1、2、3、5、6、7）による H_d,t の像 ∪ X/uT 文字（写像 27〜30、32〜34）による H_t の像。
- 前置部の帰納法で次を示した：f = 1 なら比 (π₂, π₃) は H_t に入り、さらに K と P が未投入（π₄ = π₇ = 0）なら H_d,t に入る。
  - 文字の写像と形の対応は、ヒントの表をカーネルで検査した（`hint_shapes`、`first_dead`）。

### 2.2 死経路の鎖上界（FFDead.lean、`dead_le`、FF-DOM）

- 符号が逆の向き u について ⟨u, y⟩ ≤ B_t(u)（y ∈ H_d,t）。
  - B₀ は死んだ初手点 3 個の最大値。B_{t+1}(u) = max(NC_d(u), (n + 1) B_t(−u) + n·negPart(u))。NC_d は X/uT 文字の寄与の最大値（下の段は完全な h_t）。
- 比 −1 の C0 文字（写像 0、1、3）は運搬文字に支配される。B_t(−u) ≥ |u₁| + |u₂| を使う（`Bd_lower`。定数の X 文字 28、30 と死んだ初手点から）。
- 比 n − 1 の C0 文字（写像 2、5）は、比 n で同じ offset の X 文字（写像 29、32）に支配される。0 ≤ h_t と ⟨u, y⟩ ≤ h_t(u)（H_d ⊆ H_t、`Hd_sub`）を使う。
- 停止段への展開（`dead_stop`）と閉形式（`CstD_closed`）は Phase 12 と同じ形である。

### 2.3 死経路の証明書（FFSem.lean）

- 項目は Phase 12 の vertex の項目（同じ領域 U、D、U0、同じ目的関数と制約）に、次の 2 つの形式を制約として加えたものである（`qxF`）。
  - Q₀ = z² − β₀(z + 1) + δ₀、δ₀ = (2n₀ + 1)Π(a + 1)(b + 1) − 1。
  - Q_{L−2} = z² − β_{L−2}(z + 1) + δ_{L−2}、δ_{L−2} = (2aΠ′ + 1)(b + 1) − 1。
  - W ≥ W* で非負になる（`qxF_nonneg`、Theorem 25 の i = 0、m + 1）。死んだ正準語の値は Q_i(W) になるため、等号で効く。
- 被覆（`coverOKF`、`coverOK0F`）：τ ≥ 1 の停止段では X/uT 文字だけ、τ = 0 では死んだ初手点 3 個だけを被覆すればよい。
- 停止段の補題（`stopL2F`、`stop0F`、`stopTauF`）と鍵ごとの上界（`deadkey_bound`（m ≥ 1）、`deadkey_bound0`（m = 0））。

### 2.4 生存経路（FFClass.lean、`kp_alive`、`alive_le`、S88-KTERM）

- K が投入された三つ組（|κ| = 1）では、k₁ ≥ 0 と K 項 ≥ 0 のもとで
  s_c κ + k₁π₅ + k₂π₆ ≥ −|s_c| + E、E = k₁(W − M − 1) − |k₂|(M + 1)、M = 2Π_t − 2。
  （E ≥ 0 なら Λ ≥ 1 から、E < 0 なら K 項の非負性から。）
- 証明書の目的関数（`caseTGA`）：s_f −（h_{m+1} の 8 ピース上界）+ E − |s_c| ≥ 0。Phase 11 の領域（`EL.ULowM`）で、|p| は係数ごとの絶対値で上から押さえる（`absP`、`eval_absP`）。
- P が投入された場合は、鏡映した行 (p, q₂, q₁) で同じ議論を使う。
- k₁ ≥ 0、q₂ ≥ 0 は、領域の変数で係数が非負であることをカーネルで確かめた（`kpos_of`）。

### 2.5 組み立て（FFClass.lean、FFAll.lean）

- 1 テールの定理（`ff_value`）：前置部を f = 0、K 投入、P 投入、死経路の 4 通りに分け、U + K + P ≥ 0 を示す。
  - 16 個の鍵それぞれについて、(C1) の Phase 11 証明書があるか、K 生存・P 生存・死経路（m ≥ 1 と m = 0）の証明書がそろっていること（`ffOK`）。
- `ff_cover`：第 1 族の印を持つ U 類のテールは、24 個のどれかである（カーネル検査）。
- `hFF_proved`：統合定理の仮定 (hFF)。`S88_full`：統合定理に (hU)（`remaining_hU14`）と (hFF) を与えたもの。

## 3. v2.31 との違い

- v2.31（FIRSTFAM.md）の死経路の証明書は z = β_{L−1} + w の形だった。本 Phase では Phase 12 と同じく z を自由変数にし、Q₀、Q_{L−2} を制約として加えた。
- 生存経路の証明書は、v2.31 では T ≥ 4（S₀ ≥ 10、S₁ ≥ 5）の領域を使っていた。本 Phase では Phase 11 の 5 変数領域（すべての m で有効）で全件が得られた。
- v2.31 の 240 テールの写像（直接 216、補償 24）は使っていない。Lean の統合定理は U 類の印で分けるので、216 個は (hU) 側、24 個は (hFF) 側で扱われる。

## 4. 証明書と検査

| 項目 | 件数 |
|---|---|
| 対象のテール | 24（第 1 族の印を持つ U 類 24 個に 1 つずつ） |
| (C1) の Phase 11 証明書 | 336（各テール 14 鍵） |
| 補償が必要な鍵 | 48（各テール 2 鍵。符号が逆で big が固定） |
| K 生存・P 生存の証明書 | 各 48 |
| 死経路の不等式（m ≥ 1） | 552（各テール 23） |
| 死経路の不等式（m = 0） | 96（各テール 4） |

- 探索：converter/ff_search.py（converter/ff_dead.py、ff_dead0.py、ulowm_search.py、vx_search.py を使う）。LP は候補を出すだけで、厳密な有理数で再検算する。
- 検査：Lean カーネル（`decide +kernel`）。宣言は鍵、項目、被覆ごとに分けた。
- 証明書：certs/ff_certs.json。Lean のデータ：FFData0〜5、検査：FFCheck0〜5（converter/gen_ff_lean.py で生成）。

## 5. 判定

| 判定項目 | 判定 |
|---|---|
| FIRST-FAMILY-CLASS（前置部の分類） | PROVEN（`pre_class`） |
| FIRST-FAMILY-DOM（比 −1、n − 1 の支配） | PROVEN（`dead_le`） |
| FIRST-FAMILY-QFORMS（Q₀、Q_{L−2}） | PROVEN（`qxF_nonneg`） |
| FIRST-FAMILY-DEAD | PROVEN（`deadkey_bound`、`deadkey_bound0`） |
| FIRST-FAMILY-ALIVE | PROVEN（`kp_alive`、`alive_le`） |
| FIRST-FAMILY-FREE-PART（f = 0） | PROVEN（`ff_value` の f = 0 の場合、K/P 項 ≥ 0） |
| FIRST-FAMILY-COMPENSATION-24（hFF） | PROVEN（`hFF_proved`、実経路、全 m） |
| S88（20 状態の転送、整数経路） | PROVEN（`S88_full`、仮定なし） |
| FIRST-FAMILY-MAP-240 | 不要（統合定理は U 類の印で分ける） |
| LEVEL3C、H1 | NOT-RUN |

## 6. 試験

- negative13（decide-false）4 件：空の死経路被覆、初手点 3 以上の死んだ初手、C1 文字は C0 でない、証明書のない鍵。
- refute13 3 件：比 −1 の C0 文字は運搬文字でない、比 n − 1 の C0 文字は X 文字でない、生存の下界には k₁ ≥ 0 が必要。
- positive13 3 件：`hFF_proved`、`S88_full`、`dead_le` と `pre_class` の型。
- 公理の監査：audit/AxiomAudit13.lean。
- 実行結果は §8 のとおり。

## 7. 次の段階

1. 水準 3c：20 状態の転送と網の行列式展開の接続（CascadeModel、Cauchy–Binet）。
2. H1。
3. 実経路への拡張：split 8 類の (C1) を実数の大きさで示せば、`S88_full` の整数の条件を外せる。

## 8. 実行結果

| 項目 | 結果 |
|---|---|
| 全体のビルド（lake build） | エラー 0 |
| FFCheck0〜5 のカーネル検査 | すべて成功。1 ファイル（4 テール）578〜848 秒、メモリの最大 5.12 GB |
| FFAll（`ff_cover`、`hFF_proved`、`S88_full`） | 成功。82 秒 |
| 公理の監査（Phase 03〜13） | 標準 3 公理 583 件、公理なし 20 件、propext のみ 2 件、sorryAx・ofReduceBool 0 件 |
| AxiomAudit13（本 Phase の 36 宣言） | 標準 3 公理 33 件、propext のみ 2 件（`first_dead`、`ff_cover`）、公理なし 1 件（`hint_shapes`） |
| 試験（tests/run_phase13.sh） | 155 件すべて PASS（試験 ID の一意性を含む） |
| 判定 | phase13 overall: PASS |

- 1 回目の試験の実行では、positive13 の 3 件が型名の誤り（`EL.S88.Ent` → 正しくは `EL.Deriv.Ent`）で失敗した。試験ファイルを直して全体を再実行し、すべて PASS になった。証明の本体は変更していない。
- 途中で作業環境が 1 回再起動したが、試験の実行は止まらずに完了した。
