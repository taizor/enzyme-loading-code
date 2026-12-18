# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 12）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10、Phase 11 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase11 から派生させた新しいブランチ（lean-phase12）で行います。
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

- Phase 10 まで: FEASIBILITY_REPORT_PHASE10_JA.md と CHECKPOINT.md を参照してください。
- Phase 11:
  - FEASIBILITY_REPORT_PHASE11_JA.md
  - REMAINING_SET_AUDIT.md
  - U_MULTIPLIER_SOUNDNESS_AUDIT.md、DOMAIN_CONSTRAINT_AUDIT.md
  - U_MULTIPLIER_COVERAGE.tsv、U_MULTIPLIER_PILOT_RESULTS.tsv
  - S88_REMAINING_OBLIGATIONS.tsv

### Phase 11 で証明したこと

使用した公理は標準 3 公理だけです（Phase 03〜11 の 510 宣言を監査）。

- 残存集合の完全性（`EL.RemSet`）。
- 実経路の領域制約（`EL.ULowDom`）：2Z ≥ Π、X − Π ≥ 1（t ≥ 1）、偶奇ごとの z ≥ bL、奇数 m での W_link 強化。
- 乗数付き低次元検証器（`EL.ULowM`）。
  - 符号規約：D·p = r + Σλ·Πg、r と λ は係数が非負、D > 0。
  - 8 ピースを条件付きで使う。
  - C1U への接続（`C1U_of_uM`）。
- base 309 類の C1U（`C1U_idsM`）。
- hU の 50 類への縮約（`remaining_hU11`）。

### 残り（Lean の命題として固定済み）

- (hU): remList11 の 50 類。
  - base 8：5 変数では 1 類あたり 1〜2 ケースが LP 不能。7 変数領域の標本では負の点がない。
  - split 8、base4 2：7 変数領域でも、8 ピース上界に対する負の点がある。
  - vertex 32：同上。
- (hFF): 第 1 族 24 類（補償）。
- 水準 3c、H1。

### Phase 11 継続分（2026-12-18）

- base の最後の 8 類：`C1U_of_uM2`（閾値形式 z ≥ b0、z ≥ bL2 の線形化）。base 全 1,650 類が揃った。
- split 8 類：`C1U_split`（9 つの整数部分領域、整数経路）。
- base4 2 類：`C1U_base4`（m ≥ 4）。
- `remaining_hU13`：整数経路では、残りは vertex 32 類（全 m）と base4 2 類（m ≤ 3）。hFF は 24 類。

## Phase 12 の提案（先に S88 を閉じる）

1. **共通基盤**：Lemma S64 の文字ごとの漸化式から、h の正確な鎖分解（最上位の非運搬文字、運搬鎖、停止位置 τ）を形式化します。偶数 T の追加の最終形式 Q_{L+1}（n₁ の slice）も入れます。
2. **vertex 32 類**：鎖分解と乗数検証器（`certOK_sound`）を使います（VERTEX.md の 2,976 不等式）。
3. **第 1 族 24 類**：生存経路は K/P の下界（Phase 09）と乗数検証器、死経路は鎖分解で扱います。
4. **base4 の m ≤ 3**：短い経路の命題（S150）の側で扱います。
5. その後、水準 3c と H1 に進みます。

### 資源についての注意

- 乗数付き検査は、1 チャンク 10 類で 1 類あたり約 1.2 s（CPU）でした。
- 大きな Python の標本処理を Lean のビルドと並行して走らせると、メモリが不足します（Phase 11 で 1 回起きた）。並行させないでください。
- 2 CPU・8 GB の環境では、重い Lean 処理を 1 つずつ実行し、lake clean は使いません。

## 再現

```
lake exe cache get
bash tests/run_phase11.sh
cat tests/phase11_progress.log
```
