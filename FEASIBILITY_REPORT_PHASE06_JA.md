# 優先度8 Lean 形式化 Phase 06 報告：転送文字の完全性・生成錐・元の行列式問題への接続

- 日付: 2026-12-15
- ブランチ: lean-phase06（lean-phase05 の 30deda3 から派生）
- 固定: Lean 4.36.0、Mathlib v4.36.0（fc4f59e577fe）
- 公開版 v2.31（main とタグ = 3e68c6e、Zenodo 10.5281/zenodo.24453096）は変更していない。

## 1. 要約

中核の終了条件を満たした。

- **元の局所転送からの接続**：凍結 DB の全 1,078 文字（20 状態の外積転送の頂点文字）を Lean に転記した。そこから H₀ と 37 文字を多項式恒等式として導き、元の転送の U 比の集合が Phase 05 の到達集合と等しいことを示した。
- **到達水準**：U001 と 44 件の (C1) は水準 3a に到達した。
- **生成錐**：健全性を一般定理として示した。686 件の証明書を全数カーネル検査し、1,078 文字すべてが 392 生成元の錐に入ることを示した。任意長の語への移送と、適用領域 W ≥ 2n_t − 1（W ≥ W* から導いた）も証明した。
- **未証明**：位置領域の hull（3b）、DB のネットワークからの導出とクラス分解（3c）、S55 全体、S88、S151、Theorem 25。

## 2. 数学的な内容

1. **20 状態と局所外積（A）**
   - 状態は (k,p,u; z_k,z_p,pi) で、次数の等しいものがちょうど 20 個ある（level 0〜3 で 1, 9, 9, 1）。
   - 局所外積の符号（反転数）について、結合律、次数付き反対称性、e_i ∧ e_i = 0、先頭元の contraction が無符号であることを、全部分集合でカーネル検査した。
   - 符号ゲージ D(s) = (−1)^((j−1)(u+pi)) と、その性質を示した。D = −1 は 4 状態だけで、完全語の値は一致し、接頭語は D(s) 倍、level 1 では一致する。
2. **H₀ と 37 文字（B）**
   - 初段の f 行の U 成分は、0 か (1, H₀ の点) である。9 点はすべて現れるが、相異なることは仮定していない。
   - 中間段の U ブロックは、0 か 37 写像のどれかで、後者は非 U から U への流入をもたない。
   - 単一変数クラスの語では、20 状態の積の U 比は Horig に属し、Horig = Ht（集合の等式）が成り立つ。
3. **生成錐（C）**
   - 代入 n = a + 1、W = s + 2a + 1 と符号判定は Lean の中で行い、負側の証明書も扱う。
   - 分母は定義域全体で非零であることを、定数項と係数符号から示した。
   - 非負結合は積で閉じるので、生成元語で非負な成分は全語で非負になる。
   - U-CONE-LEMMA（F の斉次性と超加法性）は、行列の錐包含とは別の定理として示した。
4. **実経路の接続（D）**：`U001_level3a` と `batch44_level3a` は、元の 20 状態文字の U 比の支持関数についての (C1) である。
5. **族補題（E）**
   - h_t(d) ≤ X·M + Z·m を示した。
   - これにより、s_f ≥ X·M + Z·m を満たす U 部分は、証明書なしで (C1) を満たす（crude 族より弱い条件）。
6. **閾値（G）**：WBOUND を t ≤ L−2 の全範囲で証明した。

## 3. 判定表

| 項目 | 判定 | 根拠 |
|---|---|---|
| TRANSFER-20-STATE-DEFINITION | PASS | `states_complete`, `level_counts` |
| LOCAL-EXTERIOR-SOUNDNESS | PARTIAL | 符号代数は全数検査済み。Mathlib.ExteriorAlgebra との同一視はしていない |
| TRANSFER-SIGN-GAUGE | PASS | `gauge_minus`, `conj_word`, `full_word`, `prefix_word`, `level1_entry`; Z02 |
| H0-DERIVATION | PASS | `first_ok`; Z06 |
| LETTER37-DERIVATION | PASS | `mid_ok`, `dataMatch_sound` |
| LETTER37-SYMBOLIC-ALIGNMENT | PASS | (n, W) の多項式恒等式（任意の n, W） |
| LOCAL-TRANSFER-COVERAGE | PASS | 728 文字すべて（`mid_ok`）; Z05, Z07 |
| REACHABLE-SET-TRANSFER | PASS | `Horig_eq`（集合の等式）、`word_ratio` |
| ORIGINAL-TRANSFER-COMPLETENESS | PARTIAL | 3a は完了。DB の導出とクラス分解は未着手 |
| CONE-CERTIFICATE-SOUNDNESS | PASS | `cert_inCone`, `signOK_sound`; Z08〜Z11 |
| GENERATOR-DOMAIN | PASS | `generator_domain`（H1 は使っていない）; Z13 |
| GENERATOR-WORD-REDUCTION | PASS | `inCone_mul`, `word_inConeL`, `stored_word_entry_nonneg` |
| U-CONE-LEMMA | PASS | `Fu_smul`, `Fu_add`, `ucone`; Z12 |
| CONE-CERTIFICATE-PILOT | PASS | 8 件（`pilot_ok`） |
| GENERATOR-COVERAGE-1078-392 | PASS | 686/686（`certs_ok`, `coverage`, `letter_inCone`） |
| POSITION-HULL-COVERAGE | NOT-RUN | — |
| LEMMA-S55 | PARTIAL | 錐の部分は完了。hull と行列式の接続が残る |
| U001-LEVEL3A | PASS | `U001_level3a` |
| BATCH44-LEVEL3A | PASS | `batch44_level3a` |
| LEVEL3B-COVERAGE | PARTIAL | 生成錐の被覆は完了。hull vertex は未着手 |
| LEVEL3C-DETERMINANT-LINK | NOT-RUN | — |
| REMAINING-MATHEMATICAL-ASSUMPTIONS | PASS | 定理の仮定はサイズ ≥ 1 と W ≥ W* だけ。限定は 3b・3c として明記 |
| SIDED-FAMILY-LEMMA | PASS | `sided_family`, `sided_le_crude` |
| FACTORIZED-SF-CRITERION | NOT-RUN | — |
| HEAVY-CASE-PILOT | NOT-RUN | U049 は未着手（s_f の展開が必要） |
| KP-GENERAL-LEMMA | NOT-RUN | — |
| FIRST-FAMILY-READINESS | PARTIAL | 依存関係のみ整理（HANDOFF） |
| VERTEX-CHAIN-READINESS | PARTIAL | `S64_eq` の再利用方針のみ |
| WBOUND | PASS | `WBOUND_L2`（t ≤ L−2）。拡張経路の t ≤ L−1 は残る |
| H1-READINESS | PARTIAL | `Wstar_mono` は証明済み。部分経路の補題は未着手 |
| CASCADE-MODEL-DESIGN | PARTIAL | 全酵素の loading 条件を維持。具体的な構成はない |
| EXTERIOR-TRANSFER-READINESS | PARTIAL | 局所部分（状態、符号、ゲージ）のみ |
| BASELINE-INTEGRITY | PASS | 派生元 30deda3。main とタグは 3e68c6e のまま |
| NEGATIVE-TESTS | PASS | 新しい反証 13 件（Z01〜Z13）と既存分 |
| AXIOM-AUDIT | PASS | axiom_audit.log（AxiomAudit3〜6） |
| FORMALIZATION-MAP-AUDIT | PASS | 台帳と DESIGN を更新 |
| REPRODUCIBILITY | PASS | `tests/run_phase06.sh`（fail-closed） |
| RESOURCE-ASSESSMENT | PASS | ピーク約 5.5 GB。重い処理は鎖で 1 つずつ実行。一括の mid はメモリ不足だったため分割した |
| PHASE07-READINESS | PASS | §5 |
| PHASE06-COMPLETE | PASS（中核） | A〜D は完了。E〜H は一部 |

## 4. 継承 PASS と新しいカーネル検査の区別

- **新しいカーネル検査（Phase 06）：**
  - TierDBData、Transfer20、Derivation、ConeCert、ConeCertAll、Cones686（10 モジュール）、Level3a。
  - AxiomAudit6。
  - テスト 14 件（反証 13 件、受理 1 件）。
- **Python 照合（新規）：** F5、F6。DB と錐証明書の転記を、凍結 ZIP と照合した。
- **継承 PASS：**
  - Phase 05 までの全定理。
  - 44 件の証明書（再実行していない）。
  - テスト 49 件（Phase 06 のビルドの上で再実行した）。

## 5. Phase 07 の優先順位（S151 へのクリティカルパス）

1. **POSITION_HULL_LEMMA と語のクラス分解（S61/S62）**：水準 3b を閉じ、S55 全体を完成させる。
2. **DB の導出**：各段の law/row ベクトルから、`wedgeSign` と contraction で局所単項式の文字を計算し、DB と記号的に一致させる（水準 3c の局所部分）。
3. **S88 の残り**：sided 族補題と U-CONE-LEMMA による族単位の証明、s_f を展開しない判定条件（U049）、K/P の補償（1,178 行と第一族 24 件）、vertex 32 件の鎖分解。
4. **H1**：`Wstar_mono` を部分経路に適用する。
5. **外積転送定理の全体**：一般カーネル還元、Cauchy–Binet、Lemma 3、具体的な CascadeModel を経て S151 と Theorem 25 に至る。
