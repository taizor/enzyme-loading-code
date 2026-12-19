# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 16）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10〜15 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase15 から派生させた新しいブランチ（lean-phase16）で行います。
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

### 残り（Theorem S151 へ）

- Lemma S56、S57（水準 0、水準 3 での語の切断）と Proposition S58（連結な語への帰着）。S59 はここで使う。
- Proposition S60（開始が開いた経路の閾値）。
- S88 以外の語の類（S90〜S92、S98、S135、S137、S139、S140、S149、S150）。
- 水準 3c：Lemma S52。入力は Section S1.2 の座標変換（Table S1）、clamp したブロック（Lemma S10、S11）、環座標の Cauchy–Binet（Lemma S34 の形）。

## Phase 16 の提案

1. Lemma S56、S57 と Proposition S58 を、20 状態の転送の語（`EL.Transfer`、`EL.TierDB`）の上で述べて証明する。S58 の帰納法では、短い経路の W* が長い経路の W* 以下であることに `S59_sub` を使う。1 段、2 段の部分経路が帰納法に現れる場合は、その扱いを先に確認する。
2. Proposition S60（開始が開いた経路）。
3. 他の語の類。S88 で使った証明書の仕組み（鎖、支配、証明書のカーネル検査）を再利用できるか調べる。
4. 水準 3c の基礎（楔積と行列式、一般化 Laplace 展開、帯状の支持による状態の制限）。

### 資源についての注意

- 鎖の証明書の検査は、1 項目あたり約 2 秒（カーネル）でした。VxCheck の 1 ファイル（2 類）で約 8 分、FFCheck の 1 ファイル（4 テール）で約 10 分です。
- 大きな Python の標本処理を Lean のビルドと並行させないでください（メモリ不足になります）。

## 再現

```
lake exe cache get
bash tests/run_phase15.sh
cat tests/phase15_progress.log
```
