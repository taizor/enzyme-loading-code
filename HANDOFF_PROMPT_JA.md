# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 04）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。** 研究中の進捗メッセージ、作業内容の説明、数学的成果の説明、障害・失敗・未解決課題、最終報告、引継ぎプロンプトが対象。コード、識別子、検証ログ、国際公開用の README は英語でよい。
2. **公開版を変更しない。** v2.31、main、タグ、Zenodo には触れない。作業はブランチ lean-phase03 から派生させる。
3. **禁止事項。** sorry、admit、独自の公理、native_decide、ofReduceBool を使わない。ハートビートの制限を外さない。Python の PASS を Lean 側の仮定にしない。
4. **区別して報告する。** 証明書の認証、命題の対応、対象補題の形式証明、S151 全体の形式証明を分ける。
5. **資源の制約。** 2 CPU、8 GB。Mathlib を読み込むだけで約 5 GB 使う。重い処理は 1 つずつ実行し、lake clean は使わない。
6. **大量の個別証明書の翻訳には戻らない。** 一般の数学補題を優先する。
7. **JMB 投稿を Lean 研究に依存させない。**

## Phase 03 の結果（詳しくは FEASIBILITY_REPORT_PHASE03_JA.md、ANALYTIC_PREMISES.tsv）

- 奇数 T では、任意の長さの経路と W ≥ W* から、次を Lean で証明した（`EL.Path.region_and_G`）。
  - 領域変数がすべて 0 以上であること。
  - 11 個の制約 G がすべて 0 以上であること。
  - 手で書き写した forms の式が、Theorem 25 の閾値形式と一致すること。
- これを U001 と 44 件の証明書定理につないだ（`U001_odd_path`、`batch_odd_path`）。
- δ_i ≤ β_i（すべての段）、W* の定義、Lemma S89 の前半（奇数 T）を証明した。
- 支持関数の定義と、その一般的な性質を証明した。
- ネットワークと stable sign などの定義を作り、S151、S54、Theorem 25 の命題を Prop として記録した（証明はしていない）。
- maxHeartbeats 0 を除去した。テストは fail-closed で 28 件 PASS。公理は標準の 3 つ（propext、Classical.choice、Quot.sound）だけ。

## Phase 04 の課題（限定試験として行う）

1. **偶数 T の閾値形式を形式化する。** 主形式と追加形式 Q_{L+1} を定義し、δ ≤ β を示し、forms（todd = false）との一致を証明して、region_and_G を偶数 T に広げる。
2. **Lemma S64、S68、DIAG を形式化する。** これで U001 について s_f − h_{L−2}(−s_U) ≥ 0 に到達することを目標とする。
3. **sided 族の補題と、s_f を展開しない判定条件。**
4. **X_t、Z_t と WBOUND を形式化する（H1 の準備）。**
5. **CascadeModel を具体的に構成する方針を立てる。**
