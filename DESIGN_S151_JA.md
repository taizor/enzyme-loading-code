# Theorem S151 / Theorem 25 の形式化設計（Phase 06 時点）

この文書は 2 部に分かれます。

- **第 I 部（現在の状態）**：Phase 06 終了時点で、各段がどこまで Lean にあるか。記号は ■ 証明済み、◧ 一部、◇ 定義のみ（命題は Prop として記録し、証明はない）、□ 未着手。
- **第 II 部（履歴）**：Phase 02〜03 の設計メモの要点。現在の状態を判断するには使わない。

原稿 v2.31 の定義を変えず、証明しやすい別の命題に置き換えることもしません。

---

## 第 I 部　現在の状態（Phase 06、ブランチ lean-phase06）

### 1. 最終命題までの依存構造

| 段 | 内容 | Lean の宣言 | 状態 |
|---|---|---|---|
| 1 | 反応ネットワーク、化学量論行列、質量作用 | `EL.Network.RNetwork`, `stoich`, `rate` | ◇ |
| 2 | 酵素カスケード（T 段、サイズ n） | `EL.Network.CascadeModel`（インタフェースのみ、具体的な構成はない） | ◇ |
| 3 | 正の定常状態 | `PosSteadyState` | ◇ |
| 4 | 化学量論部分空間の次元 r | `RNetwork.rank` | ◇ |
| 5 | e_r(J)（r 次主小行列式の和） | `er`, `jac` | ◇ |
| 6 | stable sign（局所指数安定性の**必要条件**であり十分条件ではない） | `StableSign` | ◇ |
| 7 | 酵素の loading、および「loading ≤ λ」＝**すべての触媒酵素**について ℓ(E) ≤ λ | `loading`, `LoadingLE`（Phase 04 で修正） | ◇ |
| 8 | 閾値形式と W*（両偶奇。偶数 T は主形式と追加形式の両方を含む） | `EL.Path.Q`, `Wstar`, `WstarL`, `WstarOdd`, `WstarEven`, `WstarT`, `EL.Network.Wst` | ■ |
| 9 | Theorem 1 と Cauchy–Binet による展開 | — | □ |
| 9' | 外積転送の局所部分（20 状態、局所外積の符号、符号ゲージ） | `EL.Transfer.*` | ◧（局所のみ） |
| 10 | カーネルの縮約と外積の転送 | 格納された 20 状態文字（`EL.TierDB`）。ネットワークからの導出は □ | ◧ |
| 11 | H1（S58〜S60、T173） | X_t, Z_t, Π_t の理論（`XT`, `ZT`, `PiT`, `XZ_*`）、最大根の単調性の一般補題（`Wstar_mono`） | ◧（準備のみ） |
| 12 | H2：S88 とその他 | 下の §2 | ◧ |
| 13 | Theorem S151 | `S151Statement`（両偶奇、Prop） | ◇ |
| 14 | S54 の unsafe 側（鋭さ：∀ λ > 1/W*, ∃ 状態） | `S54Statement`（両偶奇、Prop） | ◇ |
| 15 | Lemma 3（符号の厳密性） | — | □ |
| 16 | Theorem 25（λ* = 1/W*） | `Theorem25Statement`（Prop） | ◇ |

### 2. S88（段 12）の内部

| 段 | Lean の宣言 | 状態 |
|---|---|---|
| 証明書の健全性 | `EL.Cert.sound_strict` | ■ |
| 44 件の (s_f − bnd ≥ 0)（領域・G・ピースの仮定つき） | `EL.S88.Batch.batch_C1` | ■（44/1,650、6 件はメモリ不足） |
| 8 ピースの完全被覆 | `piece_cover`, `C1_covered` | ■ |
| 実経路と W ≥ W* から領域 ≥ 0 と 11 個の G ≥ 0（**両偶奇**） | `EL.Path.region_and_G_all` | ■ |
| 実経路から U001 と 44 件の s_f − bnd ≥ 0（両偶奇） | `U001_all_parities_path`, `batch_all_parities_path` | ■ |
| Lemma S89（両偶奇、偶数 T の恒等式を含む） | `S89_all`, `S89_even_identity` | ■ |
| 37 文字の転記と凍結 DB との照合（完全性の階層 1・2） | `EL.Letters.letterData`、converter/letters_to_lean.py | ■（階層 3・4 は □） |
| 具体的 Lemma S64（任意の t、基底段と帰納段） | `EL.S64.S64_eq`（S64_PROOF_AUDIT.md） | ■ |
| PREM-SIDED、DIAG、軸の上界、S68 の大きい側の等式 | `prem_sided`, `diag`, `axis_bound`, `S68_sided` | ■ |
| 支持関数の上界 h_{L−2} ≤ bnd（8 ピース） | `EL.S64.piece_bound` | ■ |
| 実経路の (C1)：s_f − h_{L−2}(−s_U) ≥ 0（U001 と 44 件、両偶奇） | `EL.S64.U001_actual_C1`, `batch44_actual_C1` | ■（到達水準 2） |
| H₀ と 37 文字を、格納された 20 状態文字から導出し、到達集合が一致すること（水準 3a） | `EL.Deriv.first_ok`, `mid_ok`, `Horig_eq`, `word_ratio`; `EL.S64.U001_level3a`, `batch44_level3a` | ■ |
| Lemma S55 の錐の部分（686 件の証明書、1,078 = 392 + 686、語への移送、適用領域） | `EL.Cone.certs_ok`, `letter_inCone`, `stored_word_entry_nonneg`, `generator_domain` | ■ |
| U-CONE-LEMMA、sided 族補題、WBOUND（t ≤ L−2） | `EL.Cone.ucone`, `EL.S64.sided_family`, `WBOUND_L2` | ■ |
| 位置領域の hull vertex、クラス分解、DB の導出（水準 3b・3c） | — | □ |
| 他の U 部分（1,606 件、vertex 32 件、first-family 24 件）、K/P 行 | — | □ |

### 3. 次に必要なもの（Phase 05 の候補）

1. （Phase 05・06 で完了）文字データ、具体的 S64、PREM-SIDED、DIAG、8 ピースの上界、U001 と 44 件の実経路 (C1)（水準 3a）、S55 の錐の部分。
2. 文字集合の完全性（転送行列からの導出）、生成元の網羅（Lemma S55）、1,650 件全体の扱い（sided 族補題を主にする）。
3. K/P の補償（S83）、H1（S58〜S60）、外積の転送。
4. CascadeModel の具体的な構成。

### 4. 原則

- 証明書の認証、命題の対応、対象補題の形式証明、S151 全体の形式証明は、それぞれ別に報告する。
- Python の PASS や保存済みのログは、Lean 側の仮定にしない。
- 使ってよい公理は、propext、Classical.choice、Quot.sound の 3 つだけ。
- S88、S151、Theorem 25 は、カーネルで証明されるまで「証明済み」と書かない。

---

## 第 II 部　履歴（Phase 02〜03 の設計メモの要点）

この部分は当時の見積もりの記録です。状態の記号は、上の第 I 部が正しいものです。

- **Phase 02 時点の設計**では、段 1〜16 はすべて □ で、段 12 の葉として個別証明書（`batch_C1`）だけがあった。`batch_C1` は「領域変数 ≥ 0、G ≥ 0、ピースの制約 ≥ 0 のとき s_f − bnd ≥ 0」という仮定つきの命題である。
- **Phase 03 開始時点の整理**では、残る仮定を次のように見積もった。W ≥ W* から G ≥ 0（中）、領域変数 ≥ 0（小）、8 ピースの被覆（小）、支持関数の上界（大）、Lemma S64（大）、U 部分と S88 の接続（中〜大）、閾値形式の定義（中）。
- **Phase 03 の結果**：奇数 T で領域と G を証明し（`region_and_G`）、U001 と 44 件につないだ（`U001_odd_path`、`batch_odd_path`）。ネットワークの定義と、奇数 T の命題を Prop として記録した。このときの `CascadeModel` は K と P の loading だけを制約していた。
- **Phase 06 での変更**：20 状態の転送、局所外積の符号、符号ゲージを定義した。凍結 DB の全文字から H₀ と 37 文字を導き、Horig = Ht を示した（水準 3a）。686 件の錐証明書を全数カーネル検査した。
- **Phase 05 での変更**：37 文字を転記し、具体的 S64・PREM-SIDED・DIAG・8 ピースの上界を証明して、U001 と 44 件の実経路 (C1) を到達水準 2 で閉じた。Phase 04 の `reach`（固定写像の反復）は一般補題として残すが、実経路は段ごとの `Ht` で扱う。
- **Phase 04 での変更**：偶数 T と両偶奇の統一（段 8、段 12）。I2 の監査で、原稿の「loading ≤ λ」はすべての酵素についての条件であることを確認し、`CascadeModel` に酵素の集合と触媒複合体を加え、命題を `LoadingLE` で書き直した。奇数 T だけの旧命題（`S151StatementOdd` など）は削除した。
