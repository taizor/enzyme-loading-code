# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 14）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10、Phase 11、Phase 12 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase13 から派生させた新しいブランチ（lean-phase14）で行います。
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

- Phase 12 まで：FEASIBILITY_REPORT_PHASE12_JA.md と CHECKPOINT.md を参照してください。
- Phase 13：FEASIBILITY_REPORT_PHASE13_JA.md、FIRST_FAMILY_COMPENSATION_AUDIT.md、S88_ASSEMBLY_AUDIT.md、S88_REMAINING_OBLIGATIONS.tsv。

### Phase 13 で証明したこと（標準 3 公理のみ）

- 前置部の分類（`EL.FF.pre_class`）：f = 1 なら比は H_t に入り、K と P が未投入なら死んだ語の到達集合 H_d,t に入る。
- 死経路の鎖上界（`dead_le`）：停止文字は X/uT 文字、τ = 0 は死んだ初手点 3 個。比 −1、n − 1 の C0 文字は支配される。
- Q₀、Q_{L−2} の非負性（`qxF_nonneg`）と、死経路の鍵ごとの上界（`deadkey_bound`、`deadkey_bound0`）。
- 生存経路の補償（`kp_alive`、`alive_le`）と 1 テールの定理（`ff_value`）。
- `hFF_proved`：統合定理の仮定 (hFF)（実経路、全 m）。
- `S88_full`：整数経路、W ≥ W* で、S88（20 状態の転送）が仮定なしで成り立つ。

### 残り

- 水準 3c（20 状態の転送から網の行列式へ）。論文の形の S88 にはこれが必要です。
- H1。
- 実経路への拡張（split 8 類の (C1) を実数の大きさで示すと、`S88_full` の整数の条件が外れる）。

## Phase 14 の提案

1. **水準 3c**：CascadeModel と Cauchy–Binet による、20 状態の転送と行列式展開の接続。
   - まず、転送行列の積の (1, 19) 成分が、網の行列式の該当する項の和になることを、小さい L で確かめる。
   - 次に、文字の積への分解（GEN-LETTERS、`EL.GenRed`）とつなぐ。
2. **H1**。
3. （任意）split 8 類の実経路化。

### 資源についての注意

- 鎖の証明書の検査は、1 項目あたり約 2 秒（カーネル）でした。VxCheck の 1 ファイル（2 類）で約 8 分、FFCheck の 1 ファイル（4 テール）で約 10 分です。
- 大きな Python の標本処理を Lean のビルドと並行させないでください（メモリ不足になります）。

## 再現

```
lake exe cache get
bash tests/run_phase13.sh
cat tests/phase13_progress.log
```
