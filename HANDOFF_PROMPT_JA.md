# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 24）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10〜23 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase23 から派生させた新しいブランチ（lean-phase24）で行います。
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

### Phase 17 で行ったこと（簡素化）

- 利用者の方針：証明書をそのまま移すのではなく、証明そのものを簡素化し、再現性の検証の手間を下げる。
- S57：中間文字の終状態への成分は、文字どおり最後の文字のどれかと同じ（または空）。検査 1 件（`coinc_ok`）に置き換え、証明書 727 件を削除した。
- S58：外側の経路の形（`EL.S58.reduction`）。仮定は W ≥ 2N_u − 1 と、片の連結な語の非負性だけ。閾値つきの形は系 `reduction_threshold`。

### Phase 18 で行ったこと（S88 の (hU) の簡素化）

- (C1) は U 部分について線形。第 1 族以外の 1,692 類の U 部分は、24 本の端の方向が張る錐に入る。
- 1,664 類を三角形 30 個の非負結合で表した（Cramer の係数の符号を領域 W ≥ 8b + 5bc − 1 で確認。実経路で成り立つ：`EL.UCone.dom_A`）。残り 4 類は基底へ。
- 基底 28 類の (C1) は既存の証明から（乗数 9、低次元 6、44 件 9、鎖 4）。`EL.UConeBase.hU_cone`、`hU_cone_nat`。
- FFAll と S88Paper は (hU) を新しい証明から得る。S88Paper の依存：189 → 146 ファイル、5.61 → 5.08 MB。
- 生成スクリプト：converter/s88_ucone（mode、ucone、hull2c、bary2、mkbase、cover、gencross、genlean）。再生成すると Lean データがバイト単位で一致する。
- 注意：第 1 族は TailPart.uMode の mode 4（0 始まりの添字）。途中で 1 ずれた集合を使う誤りがあった。

### Phase 19 で行ったこと（S88 の証明からバッチ 44 件を外す）

- audit/LogicalDeps19.lean で論理的な依存を調べると、バッチは基底 9 類を通してだけ使われていた。
- 基底 9 類：5 類は新しい乗数の証明書（404、509、1473 は `uclsM`、458、632 は `uclsM2`）。4 類（870、1439、1580、1631）はバッチの 4 件 U041〜U044 だけ（UBase4Data、UBase4）。
- 一般化した接続定理 `EL.U44.C1U_of_aligned`（UAlign）：各片で (C1) を満たし、tail に一致する U 部分から、その類の (C1)。
- バッチ関係の定理を Level3a・TailsBatch・S88Asm44 に移した（名前は同じ）。S88Asm は S82・ActualC1・Tails・TailPart を import する。
- S88Paper の依存：146 → 128 ファイル、5.08 → 3.22 MB。
- 注意：上流のファイル（GLink、Tails、S88Asm など）を変えると、下流の重いファイル（UConeChecks 約 70 分、FFCheck 6 個で約 66 分、VxCheck など）がすべてビルドし直しになる。

### Phase 20 で行ったこと（U 条件の鏡映対称性）

- 到達集合の鏡映（`EL.S64.Ht_mirror`）から `EL.UMirror.C1U_mirror`：類 v の U 部分が u の s₁、s₂ を入れ替えたものなら、u の (C1) から v の (C1)。
- 1,716 類は対 779 組と固定 158 類に分かれる（第 1 族の中も 12 組）。判定 `mirOK` は詰めた多項式の等しさ。
- 錐の項目 911（各対の小さい番号の側）、三角形 18、基底は 14 類を直接（UBase は 2 件）、14 類を鏡映で。
- 被覆の検査は 100 類ずつに分けた（1 つの定理にすると 13 GB を超えて止まった）。
- 生成：converter/s88_ucone の mirror.py、cover_rep.py、gencross_rep.py、genlean_rep.py。

### Phase 21 で行ったこと（類の値の鏡映対称性）

- σ：水準 1 の状態 2 ↔ 3、4 ↔ 7、5 ↔ 9、6 ↔ 8。中間の文字 728 個、最初の文字 79 個は σ で閉じる（FFMirror、カーネル 82 秒）。
- `EL.FF.pre_mirror`：接頭辞の行の閉性。`EL.FF.ff_value_mirror`：q の証明書から鏡映の tail q' の (hFF)。
- 第 1 族の tail 24 個は 12 組の対。証明書は 12 個分（FFData0、1、4）だけ残し、FFData2、3、5、FFCheck2、3、5 は削除した。

### Phase 22・23 で行ったこと

- Phase 22：S151 までの計画 ROADMAP_S151_JA.md（M1-a〜f、M2、M3）。
- Phase 23（M1-a の前半、FEASIBILITY_REPORT_PHASE23_JA.md）：
  - ShortBase：`EL.S58.S60_thr`（S60）、`H0_T3`（3 段の H0）、`open_len1`（1 段の開いた問題、`last0_ok`）。
  - ShortPoly：多項式への代入 `psub` と `psub_eval`。
  - Short2C：2 段の共通部分 `piece2`（切れ目の水準への射影 `Pr`、生成元の錐、係数検査）、閉じた 2 段 `closed2`（下界 3n₀(n₁ + 1) + 2n₁ − 1、`B2C_le` で 3 段の W* から）。
  - Short2O：開いた 2 段 `open2`（下界 (n₀ + 1)(n₁ + 2) + n₀(n₁ + 1) − 1、`B2O_le` で S60 の延長経路の W* から。19 分割、約 270 秒、ピーク 9.8 GB）。

### 残り（Theorem S151 へ）

- **S150 の 3 段（M1-a の後半）。** 閉じた 3 段 27,914 値（約 212 万項、β₀ − 1 で 336 値以外が通る。残りは他の下界か μQ。L ≥ 4 の中の閉じた 3 段は外側の閾値で足りるかもしれない）。開いた 3 段は、開始行を端の 12 + 36 本に縮めて 56,244 値（約 1,039 万項、下界 1 つ）。端の一覧は converter/short/start_extremes.json（converter/short/start_extremes.py：5 つの標本点での線形計画、数値。Lean には正確な錐の証明書が要る）。開始行の錐の証明書は ConeCert の certOK と同じ形（行 Z0 だけを取り出す）。
- **高速化が必要。** 今の方式（毎回 psub）は約 1,000 項/秒。代入済み因子のデータ化（1 回だけ照合）と詰めた単項式（KPoly、KPolySem の健全性を流用）を使う。
- 鎖の証明書が要る 2 類（186、197）、補題 S55 の錐の証明書の簡素化、S90〜S149 の語の類、水準 3c（Lemma S52）。

## Phase 24 の提案

1. 開始行の錐の証明書（12 + 36 本）を作り、開いた 3 段の値の数を 56,244 にする。
2. 代入済み因子と詰めた単項式で、3 段の検査の速さとメモリを測る（まず閉じた 3 段の 1 区画）。
3. 閉じた 3 段・開いた 3 段を分割して検査し、S150 を完了する。

### 資源についての注意

- 鎖の証明書の検査は、1 項目あたり約 2 秒（カーネル）でした。UConeChecks（錐の検査）は約 73 分、メモリ最大約 9.7 GB です。lake は複数のファイルを並行してビルドするので、重いファイルは 1 つずつ `lake build <名前>` で順にビルドしてください。VxCheck の 1 ファイル（2 類）で約 8 分、FFCheck の 1 ファイル（4 テール）で約 10 分です。
- 大きな Python の標本処理を Lean のビルドと並行させないでください（メモリ不足になります）。

## 再現

```
lake exe cache get
bash tests/run_phase23.sh
cat tests/phase23_progress.log
```
