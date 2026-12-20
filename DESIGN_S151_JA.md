# Theorem S151 / Theorem 25 の形式化設計（Phase 07 時点）

この文書は 2 部に分かれます。

- **第 I 部（現在の状態）**：Phase 06 終了時点で、各段がどこまで Lean にあるか。記号は ■ 証明済み、◧ 一部、◇ 定義のみ（命題は Prop として記録し、証明はない）、□ 未着手。
- **第 II 部（履歴）**：Phase 02〜03 の設計メモの要点。現在の状態を判断するには使わない。

原稿 v2.31 の定義を変えず、証明しやすい別の命題に置き換えることもしません。

---

## 第 I 部　現在の状態（Phase 07、ブランチ lean-phase07）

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
| 10 | カーネルの縮約と外積の転送 | 格納された 20 状態文字（`EL.TierDB`）。列テンプレートからの局所文字の生成と DB との双方向一致（`EL.LGen`、Phase 07）。ネットワークのカーネルからテンプレートを導く部分と、行列式との一致は □ | ◧ |
| 11 | H1（S58〜S60、T173） | Proposition S59 は完了（Phase 15）。Lemma S57（`EL.S57.S57_col`）と Proposition S58（閾値を引数にした形、`EL.S58.reduction`）は完了（Phase 16）。W* の (H1) は 3 段以上の部分経路まで。S60 は未着手 | ◧（S58 完了、短い部分経路が残る） |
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
| 位置の hull（H = Δ₁ − Δ₁、任意長の平行移動、A → B ⊆ C、多重アフィン頂点還元） | `EL.Hull.*` | ■（評価写像の接着補題は □） |
| 局所文字の導出と DB との双方向一致、ブロックアフィン性、最終段の平行移動不変性 | `EL.LGen.forward_coverage`, `reverse_coverage`, `block_affine`, `last_translation`, `gen_inCone` | ■ |
| Lemma S56 と語の分類（任意長、R0/R3/S98/S137/S139/S135/S91-92/S88/S140/S149/S150） | `EL.Words.*` | ■（被覆のみ。各クラスの値は別） |
| U001 と 44 件の U 部分 = 生成元テールの U 部分 | `EL.Tails.U001_tail_eval`, `batch44_tail` | ■ |
| 個数 3,792 / 2,907 / 1,716 / 1,178 の Lean での検査、水準 3c（行列式との一致） | — | □ |
| 他の U 部分（1,606 件、vertex 32 件、first-family 24 件）、K/P 行 | — | □ |

### 3. 次に必要なもの（Phase 08 の候補）

1. （Phase 05〜07 で完了）文字データ、具体的 S64、PREM-SIDED、DIAG、8 ピースの上界、U001 と 44 件の実経路 (C1)（水準 3a）、S55 の錐の部分、局所文字の導出、位置の hull の一般部分、語の分類、U001 と 44 件のテール接続。
2. S55 の接着補題（記号文字の評価が BlockAffine、頂点代入の健全性）。
3. 1,716 個の U 部分の分類と、sided 族補題の実適用（U049 を含む）。K/P 行の一般補題（S83）。
4. 水準 3c: 20 状態転送の積と元の行列式（Cauchy–Binet）の一致。
5. H1（S58〜S60）を `Wstar_mono` から。S55 の中で H1 を循環して使わないこと。
6. CascadeModel の具体的な構成（G 節）。

### 3'. CascadeModel と大域転送の設計（Phase 07、G）

- **区別:** S151 は安全側（λ ≤ 1/W* ⇒ stable sign）だけで、Theorem 25 はこれに S54（unsafe 側の鋭さ）と Lemma 3 を合わせたもの。S151 ≠ Theorem 25。
- **CascadeModel の構成案:** 段 t ごとに形式 T_t,0..T_t,n_t、経路酵素（上流の最上位形式と K）と P、複合体（経路 r の複合体と P の複合体、パラメータ α）を持つ `RNetwork` を作る。各種の法則ベクトルと行ベクトルが列テンプレート（`EL.LGen.cols`）になることを、原典 `check_templates` と同じ形で示す（位置 y(T_i) = Σ_{l<i} v_l、κ = y(T_n)、複合体の位置 y(T_i) + (1−α)v_i / y(T_i) + αv_i）。
- **大域転送:** e_r(J) を Cauchy–Binet で段ごとに分け、段 t の寄与が「局所単項式の文字の、位置の値での評価」の和になることを示す。値は `EL.Hull` の領域 A に入り、頂点還元で生成元の錐に入る（S55）。語の分類（`EL.Words`）でクラスごとの命題（S88 など）に振り分ける。
- **順序:** (i) 接着補題、(ii) 単一段の CascadeModel とテンプレートの一致、(iii) 多段の Cauchy–Binet 分解、(iv) クラスごとの命題の接続。

### 3''. Phase 08 での進展と次の順序

- **(i) 接着補題は局所の形で完了した。**
  - 詰め込み多項式の評価写像、記号文字 = 実文字、ブロックアフィン性、頂点代入、usedGroups の被覆を証明した。
  - これらを合成して `S55_local`、`S55_translate`、`S55_translate_last`、`S55_word` を得た。
  - 残るのは、`Hull.TierPos` からスロット変数への写像（小）と、ネットワーク行列への接続（水準 3c）である。
- **S88 の被覆を Lean で検査した。**
  - 4,752 対、3,792 非零、2,907 テール、1,716 U、1,178 K = P 鏡像。
  - S88 の残りは族ごとの非負性で、一覧は S88_REMAINING_OBLIGATIONS.tsv にある。
- **次の順序（提案）:**
  - (ii) 単一段の CascadeModel とテンプレートの一致。
  - (iii) Cauchy–Binet の段分解（水準 3c）。
  - (iv) H1 の一般転送。
  - S88 の族補題（base の 1,606 件、K/P 一般下界、vertex 32、第 1 族 24）は、(ii)〜(iv) と独立に進められる。

### 3'''. Phase 09 での進展

- S82 の構造分解を閉じた。保存文字の語について、類の値 = U 項 + K 項 + P 項 であり、U 項は f(s_f + s·y) である。
- K/P 寄与の一般下界を、実際の prefix の転送状態から導いた。
  - 1,178 個の K 類を全数検査した。
  - W ≥ W* の全ての実経路で、K 寄与と P 寄与は ≥ 0 である。
- 44 件の U 寄与を接続した。
- S88 を 20 状態転送の上で条件付きに統合し、残りを Lean の命題 (hU)、(hFF) として固定した。
- 残り:
  - (hU) 1,648 U 類（base 1,606、split 8、base4 2、vertex 32）
  - (hFF) 第 1 族 24
  - 一般の文字への多重線形な帰着
  - 水準 3c

### 3''''. Phase 10 での進展

- U 部分の低次元緩和を証明し、base 1,302 類の C1U をカーネルで得た。hU は 1,648 → 359 類になった。
- 一般文字への多重線形帰着を証明した。S88 は、生成元錐の文字（実位置の文字を含む）について、保存文字と同じ条件 hU・hFF のもとで成り立つ。
- 残り：hU 359、hFF 24、水準 3c、H1。

### 3'''''. Phase 11 での進展

- 乗数付き低次元検証器を作り、base 309 類の C1U を得た。hU は 359 → 50 類になった。
- 残り：hU 50（base 8、split 8、base4 2、vertex 32）、hFF 24、水準 3c、H1。
- 同じ方式は、S90〜S92（切断 L−3 の U 部分）にも再利用できる見込みがある。

### 3''''''. Phase 11 継続分

- base 全 1,650 類、split 8 類（整数経路）、base4 2 類（m ≥ 4）の C1U を証明した。
- 残り：vertex 32、base4（m ≤ 3）、hFF 24、水準 3c、H1。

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
