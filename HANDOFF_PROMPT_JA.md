# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 17）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10〜16 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase16 から派生させた新しいブランチ（lean-phase17）で行います。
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

- Phase 14 まで：FEASIBILITY_REPORT_PHASE14_JA.md、S88_STATEMENT_AUDIT_JA.md、CHECKPOINT.md を参照してください。
- Phase 15：FEASIBILITY_REPORT_PHASE15_JA.md、H1_S59_AUDIT_JA.md。

### Phase 14 までに証明したこと（標準 3 公理のみ）

- 論文の Theorem S88 を文言どおりの形で証明した（`EL.S88Paper.S88`、類の形 `S88_class`）。
- 水準 3c（Lemma S52）は、S88 などの語の命題を網の行列式（Theorem S151、Theorem 25）につなぐための橋渡しで、S88 そのものには要らない。

### Phase 15 で証明したこと（標準 3 公理のみ）

- Proposition S59（部分経路の単調性、S58 の仮定 H1）を T ≥ 4 のすべてで証明した。
  - `EL.H1.S59_last`：最後の段を除いた経路の W* ≤ 経路の W*。
  - `EL.H1.S59_first`：最初の段を除いた経路の W* ≤ 経路の W*。
  - `EL.H1.S59_sub`：3 段以上の任意の連続部分経路。
- 方法：c、d による最後の形式の閉じた形（H1Forms.lean）、6 族の多項式の核（H1Poly.lean、非負実数に持ち上げて `ring_nf; positivity`）、規則形式どうしの比較（H1Comp.lean）。
- 1 段、2 段の部分経路は対象外（`WstarT` の形式が意味を持つのは 3 段以上）。

### Phase 16 で証明したこと（標準 3 公理のみ）

- Lemma S57（`EL.S57.S57_col`、証明書 727 件、中間文字 528 は終状態への成分なし）。
- Lemma S56 を保存文字の語の積の上で（`prod_level`、`lo_nonneg`、`up_nonneg`、`val_single`）。
- Proposition S58（`EL.S58.reduction`）：閾値を引数にして、(H0)、(H1)、(H2：連結な語) からすべての語の非負性。
- W* の (H0)（4 段以上）と (H1)（3 段以上の部分経路）（`H0_WstarT`、`H1_WstarT`）。
- 最初の文字 17 個は水準 1 から直接 3 に上がる。f → 終状態の成分の非負性で扱った（`fin1_ok`）。

### 残り（Theorem S151 へ）

- (H1) の 1 段・2 段の部分経路と、3 段以下の経路の閾値（S150、Theorem S47）。
- Proposition S60（開始が開いた経路）。
- S88 以外の語の類（H2）。
- 水準 3c（Lemma S52）：語の値の和を網の行列式につなぐ。

## Phase 17 の提案

1. 短い経路の閾値を定め、S58 の (H0)、(H1) を W* についてすべての長さで成り立たせる。論文の S150、Theorem S47 の文言を先に確認する。
2. 開始が開いた経路の連結な語（S140、S149、S150）と S60。
3. 他の閉じた語の類（S90〜S92、S98、S135、S137、S139）。S88 の証明書の仕組みを再利用する。
4. 水準 3c の基礎。

### 資源についての注意

- 鎖の証明書の検査は、1 項目あたり約 2 秒（カーネル）でした。VxCheck の 1 ファイル（2 類）で約 8 分、FFCheck の 1 ファイル（4 テール）で約 10 分です。
- 大きな Python の標本処理を Lean のビルドと並行させないでください（メモリ不足になります）。

## 再現

```
lake exe cache get
bash tests/run_phase16.sh
cat tests/phase16_progress.log
```
