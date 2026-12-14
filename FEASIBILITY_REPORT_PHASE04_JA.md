# 優先度8 Lean 形式化 Phase 04 報告：両偶奇の閾値理論・支持関数・実経路の (C1)

- 日付: 2026-12-14
- ブランチ: lean-phase04（lean-phase03 の b3bdb3d から派生）
- 固定: Lean 4.36.0、Mathlib v4.36.0（fc4f59e577fe）
- 公開版 v2.31（main とタグ = 3e68c6e、Zenodo 10.5281/zenodo.24453096）は変更していない。

## 1. 要約

偶数 T の主形式・追加形式を定義し、両偶奇で δ ≤ β を証明した。統一した W*（`WstarT`）から、任意の長さ・両偶奇の実経路で領域 ≥ 0 と 11 個の G ≥ 0 を導き（`region_and_G_all`）、U001 と 44 件の s_f − bnd ≥ 0 につないだ。Lemma S89 は、偶数 T の恒等式を含めて完成した。X_t、Z_t、Π_t の理論と切断位置の対応も証明した。

支持関数については、抽象 Bellman 補題、H₀、DIAG の基底段までにとどまる。具体的な S64、S68、8 ピースの上界は未着手で、**実経路の (C1) は U001 についても得られていない**。CascadeModel の loading 条件は、すべての触媒酵素を対象にするよう修正した（I2）。

S88、S151、Theorem 25 の形式証明はない。

## 2. 数学的な内容

### 2.1 偶数 T の閾値形式（優先度A）

- 主形式：G = E₀(0, L−2)、e′、f′、h = n_L(n_{L−1}+1)+1 で、次のとおり定義した。
  - β_L = Gh + n_L(2e′ + n_{L−1} + 2)
  - δ_L = (n_{L−2}+1)((2n_L+1)g′ + 2n_L f′)
- 追加形式：β_{L+1}、δ_{L+1} を定義した。T = 4 では空和になるが、定義はそのまま通る。
- δ ≤ β：
  - 主形式は、領域の恒等式（RISE2：β_L − δ_L = Zc(b−1) + 2bc(X−Π) + bc）から示した。
  - 追加形式は、一般の長さで直接示した。
- 統一 W*：`WstarT T = if Odd T then WstarOdd else WstarEven`。
  - 偶数 T の W* には、段ごとの形式、主形式、追加形式がすべて入る。
  - 一般の二次式に関する補題（Path.lean）と、形式ごとの性質（EvenForms.lean）は分けてある。
  - W* ≥ 11 であり、判別式は正である（`WstarT_pos`、`disc_pos_and_root`）。

**追加形式は省けない（反証テスト X1、カーネル検査）。** T = 4、サイズ (1, 5, 10, 20)、W = 3766 では次のようになる。

- 他のすべての形式は Q ≥ 0 かつ z ≥ β を満たす。
- 追加形式だけは Q = −33856 < 0 になる。

### 2.2 両偶奇の接続（優先度B）

- `formsG_false` は rfl で通り、偶数 T の各形式（β_{L−1}、δ_{L−1}、β_{L−2}、β₀、β_L、β_L − δ_L）が Theorem 25 の形式と一致する。
- 切断の位置は m = L−3 で、T = m+4 である。todd = [m が奇数] = [T が奇数] として扱った。
- `region_and_G_all`、`U001_all_parities_path`、`batch_all_parities_path`：G ≥ 0 は仮定に置かず、実際の閾値から導いた。ここで得たのは s_f − bnd ≥ 0 であり、(C1) とは別物である。
- Lemma S89（両偶奇）：次をすべて証明した。
  - z ≥ κ(a+1)Π′ + bc
  - Π′ ≤ (z − bc)/(κ(a+1))
  - z ≥ 2κ(a+1) + bc
  - z ≥ 6Π′
  - 偶数 T の恒等式 Q_L = ρ − αX′ − γZ′

### 2.3 X_t、Z_t、Π_t（優先度C）

- 初期値、偶奇ごとの漸化式、X + Z + 1 = 2Π を証明した。
- 不等式（Π ≥ 2、X ≥ Π、Z ≥ 0、X ≥ Z、X ≤ 2Π−1、X ≥ 1）を証明した。
- 切断の対応：L−3 の Pp/Xp/Zp、L−2 の lvl2、par2 = !todd がそれぞれ一致することを示した。
- 系として WBOUND を t = L−3 について示した（`WBOUND_L3`）。

### 2.4 支持関数（優先度D・E・F）

詳しくは SUPPORT_FUNCTION_AUDIT.md にある。

- 抽象 Bellman 補題（`bellman`）を証明した。
- S64 型の 1 段の式（`S64_step_abstract`）を証明した。
- H₀ の 9 点を定義し、非空性と鏡映対称性を示した。
- DIAG の基底段を証明した。
- 文字データの書き写し、具体的な S64、S68、DIAG の帰納段、8 ピースの上界、実経路の (C1) は未着手。

### 2.5 ネットワークの命題（優先度I）

- 原稿の「loading ≤ λ」は、すべての酵素について ℓ(E) ≤ λ という意味である。
- Phase 03 の試作は K と P しか制約しておらず、これと一致していなかった。
- そこで `CascadeModel` に酵素の集合と触媒複合体を加えた。
- `S151Statement`、`S54Statement`、`Theorem25Statement` を、両偶奇かつ T ≥ 3 で Prop として定義し直した。
- S54 の鋭さの量化（∀ λ > 1/W*, ∃ 状態）は保ってある。
- 証明はしていない。

## 3. 判定表

| 項目 | 判定 | 根拠 |
|---|---|---|
| EVEN-MAIN-FORM | PASS | `betaMain`, `deltaMain`, `betaMain_eq`, `deltaMain_eq` |
| EVEN-EXTRA-FORM | PASS | `betaExtra`, `deltaExtra`（空和・T=4 を含む） |
| EVEN-DELTA-LE-BETA | PASS | `deltaMain_le_betaMain`, `deltaExtra_le_betaExtra` |
| UNIFIED-WSTAR | PASS | `WstarT`, `wstar_bounds_even`, `WstarT_pos`, `disc_pos_and_root`; X1 |
| BOTH-PARITIES-FORMS-ALIGNMENT | PASS | `formsG_false`, `*_even`, `deltaL1_any` |
| REGION-NONNEGATIVITY | PASS | `region_and_G_all` |
| G11-NONNEGATIVITY | PASS | `region_and_G_all` |
| S113-WSTAR | PASS | 両偶奇（不等号は非厳密） |
| S112-S113-LAST | PASS | 両方の最終形式で δ ≤ β と Q ≥ 0 |
| LEMMA-S89 | PASS | `S89_all`, `S89_even_identity` |
| BATCH-ANALYTIC-CONNECTION | PASS | `batch_all_parities_path`（s_f − bnd ≥ 0） |
| X-Z-PI-DEFINITION | PASS | `PiT`, `XT`, `ZT`, `XZ_init` |
| X-Z-PI-RECURRENCES | PASS | `PiT_succ`, `XT_succ`, `ZT_succ`, `XZ_sum`, `XZ_bounds` |
| CUT-ALIGNMENT | PASS | `cut_m`, `cut_lvl2`, `L2_parity`; X4 |
| REACHABLE-SET-DEFINITION | PARTIAL | 抽象 H_t と H₀。文字データと完全性はない |
| AFFINE-BELLMAN-LEMMA | PASS | `bellman` |
| S64-TRANSFER-ALIGNMENT | NOT-RUN | 文字データ未転写 |
| LEMMA-S64 | PARTIAL | 抽象形のみ |
| LEMMA-S68 | NOT-RUN | — |
| DIAG | PARTIAL | 基底段のみ（`DIAG_base`; X3） |
| SUPPORT-BOUND-8-PIECES | NOT-RUN | — |
| U001-ACTUAL-C1 | NOT-RUN | h ≤ bnd が欠ける |
| BATCH44-ACTUAL-C1 | NOT-RUN | 同上 |
| SIDED-FAMILY-LEMMA | NOT-RUN | — |
| FACTORIZED-SF-CRITERION | NOT-RUN | — |
| HEAVY-CASE-PILOT | NOT-RUN | — |
| WBOUND | PARTIAL | t = L−3 のみ（`WBOUND_L3`） |
| H1-READINESS | PARTIAL | X/Z/Π、S89、W* は揃った。S58〜S60 は未着手 |
| CASCADE-MODEL-DESIGN | PARTIAL | インタフェースのみ。具体的な構成はない |
| LOADING-STATEMENT-AUDIT | PASS | 全酵素への修正（I2） |
| S151-STATEMENT-DEFINITION | PASS | `S151Statement`（Prop、未証明） |
| THEOREM25-STATEMENT-DEFINITION | PASS | `Theorem25Statement`（Prop、未証明） |
| BASELINE-INTEGRITY | PASS | 派生元 b3bdb3d。main とタグ v2.31 = 3e68c6e は不変 |
| NEGATIVE-TESTS | PASS | 新しい反証 5 件と継承の 21 件 |
| AXIOM-AUDIT | PASS | 標準 3 公理のみ。sorry と ofReduceBool はない |
| FORMALIZATION-MAP-AUDIT | PASS | 台帳を更新し、DESIGN を現状と履歴に分離 |
| REPRODUCIBILITY | PASS | `tests/run_phase04.sh`（fail-closed） |
| RESOURCE-ASSESSMENT | PASS | ピーク約 5.3 GB。重い処理は 1 つずつ実行 |
| PHASE05-READINESS | PASS | §5 |
| PHASE04-COMPLETE | PARTIAL | 優先度A〜C は完了。D〜H は一部 |

## 4. 継承した PASS と新しいカーネル検査の区別

- **新しいカーネル検査（Phase 04）：**
  - EvenForms、BothParities、BothG の各モジュールと、SupportFn・Network の追加部分。
  - AxiomAudit4 の 38 宣言。
  - テスト 8 件（反証 X1〜X5、受理 P1〜P3）。
- **継承 PASS（Phase 01〜03）：**
  - 44 件の証明書（`batch_C1`）、族補題、被覆。
  - 凍結データとの照合（50/50）。
  - テスト 28 件。
  - 44 件の証明書は再実行していない。テストランナーでは、28 件を Phase 04 のビルドの上でもう一度実行した。
- **テスト件数：** 現在は 36 件（Phase 03 の 28 件 ＋ 新規 8 件）。Phase 02 時点では 23 件だった。

## 5. Phase 05 の優先順位（提案）

1. 文字データを Nat 符号化で書き写して照合し、具体的な S64、S68、DIAG の帰納段、8 ピースの上界を証明する。目標は U001 の実経路 (C1)、次に 44 件。
2. S88 の一般証明の残り：生成元の網羅（Lemma S55）と、族補題による被覆の拡大。1,650 件を個別に翻訳する方法には戻らない。
3. K/P の補償（S83、1,178 行）。
4. H1（S58〜S60）。WBOUND を原稿の段の位置と照合する。
5. 外積の転送定理と、CascadeModel の具体的な構成。
