# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 10）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase09 から派生させた新しいブランチ（lean-phase10）で行います。
3. **禁止事項**
   - sorry、admit、独自の公理、native_decide、ofReduceBool を使わない。
   - ハートビートの制限を外さない。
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
   - 2 CPU、8 GB で、Mathlib を読み込むだけで約 5 GB を使います。
   - 重い処理は 1 つずつ実行し、lake clean は使いません。
   - 重いモジュールは import の鎖にして、並列ビルドでメモリ不足にならないようにします。
6. **JMB 投稿を Lean 研究に依存させない。**

## これまでの結果

- Phase 08 まで: FEASIBILITY_REPORT_PHASE08_JA.md と CHECKPOINT.md を参照してください。
- Phase 09:
  - FEASIBILITY_REPORT_PHASE09_JA.md
  - KP_LOWER_BOUND_AUDIT.md
  - S82_DECOMPOSITION_AUDIT.md
  - S88_ASSEMBLY_AUDIT.md
  - S88_REMAINING_OBLIGATIONS.tsv

### Phase 09 で証明したこと

使用した公理は標準 3 公理だけです。

- TierPos から S55 への接続と、語の版。
- K 行の ↔ と、P 行の鏡映。
- 全保存文字の水準 1 での分類と、prefix の不変条件。
- K/P の一般下界と、1,178 個の K 類の全数検査。W ≥ W* の全経路・全語・全 4,752 対で、K 寄与と P 寄与は ≥ 0。
- S82 の分解。
- 44 個の U 類での (C1)。
- S88 の条件付き統合（20 状態転送、保存文字の語）。

### 残り（Lean の命題として固定済み）

- (hU): 次の U 類の `EL.S88Asm.C1U`（計 1,648 個）。
  - base 1,606
  - split 8
  - base4 2
  - vertex 32
- (hFF): 第 1 族 24 U 類のテールの非負性。U の下界と K/P の下界を組み合わせて補償する。
- 第 1 族 240 テールの種類写像。
- 一般の文字への多重線形帰着。
- 水準 3c と H1。

## Phase 10 の提案（S88 の残りを先に閉じる）

1. **U 部分の低次元方式の試行**（U049 を含む約 5 件）。K/P で有効だった、緩和領域の 4 変数への写像を、8 片の支持関数上界と組み合わせて試します。巨大な完全展開は繰り返しません。
2. 低負荷なら、**base 族への一括適用**。1,606 件を個別に翻訳することはしません。
3. **split・base4 の領域条件**。
4. **第 1 族の補償**（U の下界 + K/P の下界）と、**vertex の鎖補題**。
5. その後に、**水準 3c と H1** に進みます（DESIGN_S151_JA.md の Phase 09 の節）。

### 資源についての注意

- `decide +kernel` は 1 宣言を小さく保ちます。K 行の検査では 20 行が上限の目安でした。
- 2 CPU・8 GB の環境では、重い Lean 処理を 1 つずつ実行し、lake clean は使いません。
- 最大常駐メモリは約 5.3 GB でした。

## 再現

```
lake exe cache get
bash tests/run_phase09.sh
cat tests/phase09_progress.log
```
