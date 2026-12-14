# 優先度8 Lean 形式化 Phase 05 報告：具体的支持関数の形式証明と実経路 (C1)

- 日付: 2026-12-14
- ブランチ: lean-phase05（lean-phase04 の f2a1da3 から派生）
- 固定: Lean 4.36.0、Mathlib v4.36.0（fc4f59e577fe）
- 公開版 v2.31（main とタグ = 3e68c6e、Zenodo 10.5281/zenodo.24453096）は変更していない。

## 1. 要約

中核の終了条件を達成した。

- 37 文字を凍結 DB から転記・照合し、段ごとの到達集合 H_t を定義した。
- 8 方向への帰着補題と 296 不等式のカーネル検査をもとに、具体的 Lemma S64 を任意の t で証明した（基底段は別証明）。
- 続けて PREM-SIDED、DIAG、8 ピースの上界を証明した。
- これにより **U001 と 44 件の実経路 (C1)**、s_f − h_{L−2}(−s_U) ≥ 0 が、両偶奇・任意長で、サイズ ≥ 1 と W ≥ W* の仮定だけで成り立つ。

到達したのは水準 2（転記した文字の到達集合に対する (C1)）である。文字集合の完全性（水準 3）、S88、S151、Theorem 25 は証明していない。

## 2. 数学的な内容

1. **転送文字と到達集合（A）**
   - `letterData` の 37 写像は、いずれも y ↦ g·y + v 型で、g と v は n の一次式である。
   - `Ht`：H₀ = H0(n₀)、H_{t+1} = ∪ f_i(H_t)。段 t+1 の文字はサイズ n_{t+1} を使う。
   - サイズへの依存は `Ht_congr`、非空性は `Ht_ne`、鏡映対称性は `Ht_mirror` で示した。
   - H₀ の 9 点が常に相異なるとは仮定していない（Finset として扱っている）。
2. **8 方向への帰着（B2）**
   - 錐分解（`cone_decomp`）と錐線形性（`ConeLin`）から、`ray_reduce` を一般補題として証明した。
   - この補題は S64、PREM-SIDED、反証テストで再利用している。
3. **具体的 S64（B1・B3〜B5）**
   - 296 不等式は Bool の判定 1 つにまとめ、カーネルの decide で検査した。
   - 達成文字は C1:01/10、FC:00/10、X:01/10、X:00/10 と、carrier の C0:10/00、C0:10/01。
   - 基底段では b ≥ M を仮定せず、u ≥ 0 の錐で a ≥ b + M を使った。
   - 詳細は S64_PROOF_AUDIT.md にある。
4. **PREM-SIDED と S68（C）**
   - h_t ≤ F_t を、両偶奇・任意の t で示した。不変量 Z ≥ 1、X − Z ≥ 1 も証明した。
   - 混合符号の漸化式と初期値を示した。
   - x ≥ z ≥ 0 で、大きい側の等式（偶数 t は p_t、奇数 t は q_t が X_t·x + Z_t·z）を示した。
   - Lemma S68 の canonical word などは形式化していない。
5. **DIAG（D）**：h_t(±(1,1)) ≤ Π_t − 1 を任意の t で示した。t = 1 で等号が成り立つ例があるので、強化はできない（Y6）。
6. **8 ピース（E）**
   - 混合符号は F_t で抑えた。
   - 同符号は h(d) ≤ (M−m)·h(±e_big) + m·h(±(1,1)) に、軸の上界と DIAG を組み合わせて抑えた。
   - 現行の `piece` の bnd を、全 8 ピース・両偶奇で厳密に導いた。
7. **実経路 (C1)（F）**：`actual_C1` は証明書定理を持つ任意の U 部分に適用でき、U001 と 44 件はその系である。
8. **追加（H）**
   - 最大根の単調性 `Wstar_mono` を証明した（Δβ ≥ 0、2Δβ − Δδ ≥ 0、z* ≥ 1）。
   - WBOUND の必要範囲を原稿で確認した。S141 は t ≤ L−2 を S112-S113-LAST から導き、EXT-BOUND は拡張経路で t ≤ L−1 を使う。Lean で示したのは t = L−3 だけである。

## 3. 判定表

| 項目 | 判定 | 根拠 |
|---|---|---|
| TIER-DEPENDENT-REACH | PASS | `Ht`, `Ht_ne`, `Ht_congr`; Y1 |
| LETTER-37-TRANSCRIPTION | PASS | `letterData`（水準 1） |
| FROZEN-LETTER-ALIGNMENT | PASS | F3（37/37 一致）、F4（改ざんを拒否）。Python 側の照合 |
| REACH-MIRROR-INVARIANT | PASS | `mirror_ok`, `Ht_mirror` |
| ORIGINAL-TRANSFER-COMPLETENESS | NOT-RUN | 水準 3・4（転送行列からの導出、S55） |
| EIGHT-RAY-REDUCTION | PASS | `cone_decomp`, `ray_reduce` |
| LETTER-RAY-296 | PASS | `letters_ok`（decide） |
| S64-ATTAINMENT | PASS | `c1_le`, `c2_le`; Y3, Y10 |
| S64-BASE-STEP | PASS | `hT0_neg_ge`, `hT0_pos_ge`, `K_le_base`; Y2 |
| S64-INDUCTION | PASS | `K_le_step`, `S64_and_ge` |
| LEMMA-S64 | PASS | `S64_eq`（転記した文字集合について） |
| MIXED-SIGN-RECURRENCE | PASS | `mixed_rec`, `mixed_init` |
| S68-SIDED-BOUND | PASS | `S68_sided`（大きい側の等式と差）。S68 の他の内容は対象外 |
| PREM-SIDED | PASS | `prem_sided`; Y4, Y5 |
| DIAG-INDUCTION | PASS | `diag`; X3, Y6 |
| AXIS-BOUND | PASS | `axis_bound` |
| SUPPORT-BOUND-8-PIECES | PASS | `piece_bound`; Y7, Y9 |
| U001-ACTUAL-C1 | PASS | `U001_actual_C1`（水準 2） |
| BATCH44-ACTUAL-C1 | PASS | `batch44_actual_C1`（水準 2） |
| GENERATOR-ALIGNMENT | NOT-RUN | 元の生成元集合との接続はしていない |
| REMAINING-ASSUMPTIONS | PASS | 定理の仮定はサイズ ≥ 1 と W ≥ W* だけ。限定は完全性（水準 3） |
| S55-READINESS | PARTIAL | 依存関係を整理（§5） |
| SIDED-FAMILY-LEMMA | NOT-RUN | — |
| FACTORIZED-SF | NOT-RUN | — |
| KP-COMPENSATION-READINESS | PARTIAL | 設計方針のみ（§5） |
| WBOUND-ALIGNMENT | PARTIAL | 必要範囲を確定。証明は L−3 のみ |
| H1-READINESS | PARTIAL | `Wstar_mono` を証明。S58〜S60 は未着手 |
| CASCADE-MODEL-DESIGN | PARTIAL | 全酵素の loading 条件を維持。具体的な構成はない |
| BASELINE-INTEGRITY | PASS | 派生元 f2a1da3。main とタグは 3e68c6e のまま |
| NEGATIVE-TESTS | PASS | 新しい反証 10 件と、継承の 21 件・反証 5 件 |
| AXIOM-AUDIT | PASS | 103 宣言。標準 101、公理なし 2、不正 0 |
| REPRODUCIBILITY | PASS | `tests/run_phase05.sh`（fail-closed） |
| FORMALIZATION-MAP-AUDIT | PASS | 台帳と DESIGN を更新 |
| RESOURCE-ASSESSMENT | PASS | ピーク約 5.2 GB。重い処理は 1 つずつ実行 |
| PHASE06-READINESS | PASS | §5 |
| PHASE05-COMPLETE | PASS（中核） | A〜F は完了。G は一部、H は一部 |

## 4. 継承 PASS と新しいカーネル検査の区別

- **新しいカーネル検査（Phase 05）：**
  - LetterData、Cones、Letters、S64、Sided、ActualC1、H1Mono。
  - AxiomAudit5 の 37 宣言。
  - テスト 11 件（反証 Y1〜Y10、受理 P5）。
- **Python 照合（新規）：** F3、F4。
- **継承 PASS：**
  - 44 件の証明書（再実行していない）。
  - 閾値理論（Phase 04）。
  - テスト 36 件（Phase 05 のビルドの上で再実行した）。

## 5. Phase 06 の優先順位（提案）

1. **S55 と文字集合の完全性**
   - 37 文字と H₀ を、tier letter database の転送行列から導く（水準 3）。
   - 1,078 文字から 392 生成元への縮約は、U-CONE-LEMMA（F の斉次性と超加法性）と非負結合の健全性で扱う。
2. **sided 族補題**：PREM-SIDED と DIAG を前提に、s_f を展開しない判定条件を作る。5 件程度で試し、U049 を含める。
3. **K/P の補償（S83）**
   - 通常の 1,178 行と、first-family 24 件の不足量補償を分ける。
   - vertex 32 件の鎖分解は `S64_eq` で扱う。
4. **H1（S58〜S60）**：`Wstar_mono` を適用する。WBOUND を t ≤ L−2 に広げる。
5. **外積の転送と、CascadeModel の具体的な構成。**
