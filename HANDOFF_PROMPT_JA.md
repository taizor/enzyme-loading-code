# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 07）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」など）を混ぜてはいけません。これまで何度も指摘されています。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-phase06 から派生させた新しいブランチで行います。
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

## Phase 06 の結果（FEASIBILITY_REPORT_PHASE06_JA.md、TRANSFER_COMPLETENESS_AUDIT.md、GENERATOR_CONE_AUDIT.md）

**証明済み**（標準 3 公理のみ）：
- **20 状態の転送**：状態空間の完全性、局所外積の符号代数、符号ゲージ（完全語、接頭語、level 1）。
- **H₀ と 37 文字の導出**：凍結 DB の全 1,078 文字を Lean に転記し、導出した（`first_ok`, `mid_ok`）。
  - `Horig = Ht`（集合の等式）。
  - 20 状態の積の U 比は Horig に属する（`word_ratio`）。
  - **U001 と 44 件の (C1) が水準 3a に到達した**（`U001_level3a`, `batch44_level3a`）。
- **生成錐**：
  - 一般健全性（代入と符号判定は Lean の中で行う）。
  - **686 件すべての証明書をカーネルで検査した**。中間段は 56 件ずつ 8 モジュールに分けた。
  - 1,078 文字はすべて 392 生成元の錐に入る。
  - 任意長の語への移送と、成分の非負性の伝播。
  - U-CONE-LEMMA。
  - 適用領域：W ≥ W* なら全段で W ≥ 2n_t − 1。H1 は使っていない。
- **sided 族補題**：s_f ≥ X·M + Z·m なら (C1)。証明書は不要で、crude 族より弱い条件。
- **WBOUND**：t ≤ L−2 の全範囲。
- **テスト**：65 件すべて PASS（反証 28 件を含む）。

**未証明**：
- 局所外積を Mathlib の ExteriorAlgebra と同一視すること。
- DB の文字をネットワークから導出すること（lib/letters.py）。
- 語のクラス分解（Lemma S61/S62、S82）。
- 位置領域の hull（POSITION_HULL_LEMMA）。
- S55 全体、K/P の補償、第一族、vertex、H1、S88、S151、Theorem 25。

## Phase 07 の課題（S151 へのクリティカルパス順の提案）

1. **水準 3b・3c の完成**
   - POSITION_HULL_LEMMA（位置領域の hull vertex の被覆）を形式化する。
   - 語のクラス分解（S61/S62：単一変数、rise、dead、K/P、vertex）を、格納された 20 状態文字の上で形式化する。
   - これで S55 全体が閉じる。
2. **DB の導出（外積転送の局所版）**
   - 各段の種の law/row ベクトルから、局所単項式の文字を `wedgeSign` と contraction で計算する。
   - その結果が格納された DB と一致することを、記号的に証明する（verify_letter_algebra の Lean 版）。
3. **S88 の残り**
   - sided 族補題と U-CONE-LEMMA で、残る 1,606 件の base U 部分を族ごとに閉じる。s_f を展開しない判定条件を作り、U049 を試す。
   - K/P の補償（通常の 1,178 行と、第一族 24 件の不足量補償）。
   - vertex 32 件の鎖分解。`S64_eq` を再利用する。
4. **H1（S58〜S60）**：`Wstar_mono` を部分経路の Δβ, Δδ に適用する。
5. **外積転送定理の全体**：一般カーネル還元、Cauchy–Binet、Lemma 3、具体的な CascadeModel。これで S151 と Theorem 25 に至る。

## 再現

```
lake exe cache get
bash tests/run_phase06.sh   # 約 35 分
```
