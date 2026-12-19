# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 13）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10、Phase 11 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase12 から派生させた新しいブランチ（lean-phase13）で行います。
3. **禁止事項**
   - sorry、admit、独自の公理、native_decide、ofReduceBool を使わない。
   - ハートビートの制限を外さない（有限の値に上げるのはよい）。
   - Python の PASS を Lean 側の仮定にしない。
   - クラッシュ、タイムアウト、メモリ不足を「拒否」として数えない。
   - `decide +kernel` はカーネル検査なので使ってよい。
4. **到達水準を区別する。**

   | 水準 | 内容 |
   |---|---|
   | 1 | 証明書の不等式 |
   | 2 | 転記した文字の到達集合に対する (C1) |
   | 3a | 元の局所転送との対応 |
   | 3b | 全文字と hull vertex の被覆 |
   | 3c | 元の行列式展開との接続 |
   | 4 | S88 |
   | 5 | S151 |
   | 6 | Theorem 25 |

5. **資源の制約**
   - 2 CPU、8 GB で、Mathlib と本研究のモジュールを読み込むだけで約 5 GB を使います。
   - 重い処理は 1 つずつ実行し、lake clean は使いません。
   - カーネル検査は、1 宣言あたりの計算量を小さく保ちます（Phase 12 では、1 類をまとめた検査がメモリ不足で 2 回落ちた。鍵ごと・項目ごとに分けて解決した）。
6. **JMB 投稿を Lean 研究に依存させない。**

## これまでの結果

- Phase 11 まで：FEASIBILITY_REPORT_PHASE11_JA.md と CHECKPOINT.md を参照してください。
- Phase 12：FEASIBILITY_REPORT_PHASE12_JA.md、VERTEX_CHAIN_AUDIT.md、SPLIT_BASE4_AUDIT.md、S88_ASSEMBLY_AUDIT.md、S88_REMAINING_OBLIGATIONS.tsv。

### Phase 12 で証明したこと（標準 3 公理のみ）

- h の正確な鎖分解（`EL.Chain`）：運搬文字 6、7（比 −(n + 1)）、`chain_le`、`chain_stop`、閉形式 `Cst_closed`、連結 `concat`。
- 停止段の変数と Theorem 25 の形式（`EL.Vx.beta_tau`、`delta_tau`、`betaExtra_tau1`、`seg_eq`、`seg_cut`）。
- 領域 U、D、U0 の制約の非負性（`cutG_nonneg`、`gD_nonneg`、`gU0_nonneg`）。
- 停止値の上界と支配関係（`K_le_letB`、`K_le_letH0`、`K_dom`、`ip_pt_dom`）。
- vertex 32 類と base4 2 類の C1U（実経路、全 m）：`C1U_vx34`。
- `remaining_hU14`：第 1 族以外のすべての U 類で C1U（整数経路。split 8 類のため）。

### 残り

- (hFF)：第 1 族 24 類の補償。統合定理 `EL.S88Asm.S88_assembly` に残る唯一の仮定です。
- 水準 3c（20 状態の転送から網の行列式へ）、H1。

## Phase 13 の提案

1. **第 1 族 24 類（hFF）**（v2.31 の FIRSTFAM.md、lib/firstfam.py）
   - prefix を最上位の非運搬文字で分類する（C0 は K と P を運ぶ。C1 は K に入り P を消す。FC は P に入り K を消す。X と uT は両方を消す）。
   - 生存経路：値 ≥ s_f − h_{L−2}(−s_U) + E_K − |s_c|。E_K = k₁(W − m − 1) − |k₂|(m + 1)（S88-KTERM）。h は 8 ピースで押さえ、Phase 11 の乗数検証器（`certOK_sound`）を使う。
   - 死経路：値 = s_f + s_U·y（y は死んだ hull）。Phase 12 の鎖分解を、停止文字 X、uT と死んだ初手点に制限して使う。比 −1 と比 n − 1 の運搬文字は支配される（G_{t−1}(±d) ≥ n(|d₁| + |d₂|)）。制約には Q₀ と Q_{L−2} を加える（死んだ正準語の値が Q_i(W) になり、等号で効く）。
   - f = 0：Λk₁ ≥ 0、Λq₂ ≥ 0（S88-KP）。
   - 本 Phase の z を自由変数にする方式（多項式が小さい）を使うとよい。
2. **水準 3c**：CascadeModel と Cauchy–Binet による、20 状態の転送と行列式展開の接続。
3. **H1**。

### 資源についての注意

- 鎖の証明書の検査は、1 項目あたり約 2 秒（カーネル）でした。VxCheck の 1 ファイル（2 類）で約 8 分です。
- 大きな Python の標本処理を Lean のビルドと並行させないでください（メモリ不足になります）。

## 再現

```
lake exe cache get
bash tests/run_phase12.sh
cat tests/phase12_progress.log
```
