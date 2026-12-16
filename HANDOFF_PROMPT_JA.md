# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 11）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase10 から派生させた新しいブランチ（lean-phase11）で行います。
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

- Phase 09 まで: FEASIBILITY_REPORT_PHASE09_JA.md と CHECKPOINT.md を参照してください。
- Phase 10:
  - FEASIBILITY_REPORT_PHASE10_JA.md
  - U_LOW_DIMENSIONAL_AUDIT.md、U_PILOT_RESULTS.tsv
  - CLASSVAL_MULTILINEARITY_AUDIT.md
  - S88_ASSEMBLY_AUDIT.md、S88_REMAINING_OBLIGATIONS.tsv

### Phase 10 で証明したこと

使用した公理は標準 3 公理だけです（Phase 03〜10 の 430 宣言を監査）。

- U 義務の 5 変数緩和と、その健全性（`EL.ULow.C1U_of_uLow`）。
  - 切断の関係 W + 1 ≥ 2bΠ + bcX（`W_link`）
  - sided の上界 h ≤ X·max + Z·min（`h_sided`）
- base 1,302 類のカーネル検査と C1U（`C1U_passList`）。新規は 1,289 類で、13 類は 44 件と重なる。
- hU の削減（`remaining_hU10`）。残りは 359 類。
- 一般文字への多重線形帰着と S88 の転送（`EL.GenRed.S88_general`、`S88_letterAt`）。条件は保存文字の場合と同じ hU・hFF。

### 残り（Lean の命題として固定済み）

- (hU): 359 U 類の `EL.S88Asm.C1U`。
  - base 317：乗数あり 188、乗数なし・非 crude 129。低次元検査では不合格。
  - split 8
  - base4 2
  - vertex 32
- (hFF): 第 1 族 24 類（補償）と、240 テールの種類写像。
- 水準 3c と H1。

## Phase 11 の提案（S88 の残りを先に閉じる）

1. **base 317 類：乗数付きの低次元検査**
   - 検査の形：s_f ± X s₁ ± Z s₂ + Σ λ_k·(非負の領域式) の係数がすべて非負。
   - 乗数 λ は Python で探し、カーネルで再検査します。Python の結果は前提にしません。
   - 計測値は 0.34 s/類だったので、計算量は小さいと見込みます。
2. **split 8・base4 2**：部分領域を Lean の命題として書き出し、部分領域ごとに同じ検査器を使います。
3. **第 1 族 24・vertex 32**：補償の不等式と鎖補題。
4. その後、水準 3c と H1 に進みます（DESIGN_S151_JA.md）。

### 資源についての注意

- `decide +kernel` は 1 宣言 20 類が目安です。最大常駐メモリは約 5.1 GB でした。
- `remU.length` のような全体の計数をカーネルで行うと、メモリ不足になりました（5.7 GB）。繰り返さないでください。
- 2 CPU・8 GB の環境では、重い Lean 処理を 1 つずつ実行し、lake clean は使いません。

## 再現

```
lake exe cache get
bash tests/run_phase10.sh
cat tests/phase10_progress.log
```
