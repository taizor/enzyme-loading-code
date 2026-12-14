# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 05）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。** 研究中の進捗メッセージ、作業内容の説明、数学的成果の説明、障害・失敗・未解決課題、検証結果、最終報告、引継ぎプロンプトが対象です。途中経過の短いメッセージも日本語にします（これまで何度も英語が混じったと指摘されています）。コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。** v2.31、main、タグ、Zenodo には触れません。作業は lean-phase04 から派生させた新しいブランチで行います。
3. **禁止事項。**
   - sorry、admit、独自の公理、native_decide、ofReduceBool を使わない。
   - ハートビートの制限を外さない。
   - Python の PASS を Lean 側の仮定にしない。
   - クラッシュ、タイムアウト、メモリ不足を「拒否」として数えない。
4. **区別して報告する。** 次の四つは別々に報告します。S88、S151、Theorem 25 は、カーネルで証明されるまで「証明済み」と書きません。
   - 証明書の認証
   - 命題の対応
   - 対象補題の形式証明
   - S151 全体の形式証明
5. **資源の制約。**
   - 環境は 2 CPU、8 GB です。Mathlib を読み込むだけで約 5 GB を使います。
   - 重い処理は 1 つずつ実行し、lake clean は使いません。
   - 44 件を無条件に再実行しない。1,650 件の全実行はしない。
6. **JMB 投稿を Lean 研究に依存させない。**

## Phase 04 の結果（FEASIBILITY_REPORT_PHASE04_JA.md、SUPPORT_FUNCTION_AUDIT.md）

**証明済み（標準 3 公理のみ）**
- 偶数 T の主形式と追加形式 Q_{L+1}。両偶奇の δ ≤ β。
- 統一 W*（`EL.Path.WstarT`）。W* ≥ 11 で、判別式は正。
- 両偶奇・任意の長さで、実経路と W ≥ W* から次が成り立つ。
  - 領域 ≥ 0 と 11 個の G ≥ 0（`region_and_G_all`）。
  - U001 と 44 件の s_f − bnd ≥ 0（`batch_all_parities_path`）。これは (C1) とは別物です。
- Lemma S89 の全体（`S89_all`、`S89_even_identity`）。
- X_t、Z_t、Π_t の理論と切断位置の対応。WBOUND は t = L−3 のみ。
- 抽象 Bellman 補題、S64 型の 1 段の式、H₀（9 点）、DIAG の基底段。

**修正**
- CascadeModel の loading 条件を、すべての触媒酵素を対象にするよう直した。
- S151、S54、Theorem 25 の命題を、両偶奇の Prop として定義し直した。証明はしていません。

**未着手**
- 文字データ、具体的な S64、S68、DIAG の帰納段、8 ピースの上界、実経路の (C1)。
- sided 族、heavy の試験、H1、CascadeModel の具体的な構成。

**テスト**
- 36 件、fail-closed で全件 PASS。
- 追加形式を省けないこと（T = 4、サイズ (1, 5, 10, 20)、W = 3766 で Q_extra = −33856）は、反証テスト X1 で示した。

## Phase 05 の課題（優先順）

1. lib/core_d.py の文字データ（各段の g_l, v_l）を Nat 符号化で書き写し、Python と照合する。`bellman` と `h_scale` から具体的な S64 の再帰を導き、S68（p_t, q_t、RISE2 と同じ方法）、DIAG の帰納段、8 ピースの上界を証明する。目標は U001 の実経路 (C1)、次に 44 件。
2. S88 の一般証明の残り：Lemma S55（生成元の網羅）と、族補題による被覆の拡大。
3. K/P の補償（S83）、H1（S58〜S60）。WBOUND を原稿の段の位置と照合する。
4. 外積の転送定理と、CascadeModel の具体的な構成。

## 再現

`lake exe cache get` を実行し、続けて `bash tests/run_phase04.sh` を実行します。所要時間は約 15 分です。
