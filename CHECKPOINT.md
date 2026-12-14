# CHECKPOINT — 優先度8 Lean 形式化 Phase 04（2026-12-14）

## 報告言語（必ず引き継ぐこと）

途中経過、作業説明、障害報告、数学的説明、検証結果、最終報告、引継ぎプロンプトは、**すべて日本語**で書く。コード、識別子、検証ログ、国際公開用の README は英語のままでよい。

## 状態

- **公開版:** v2.31 は凍結済み。main とタグ v2.31 は 3e68c6e、Zenodo は 10.5281/zenodo.24453096。どれも変更していない。
- **Lean の作業:**
  - lean-phase01 は d7d1245。
  - lean-phase02 は 63a3d0a。
  - lean-phase03 は b3bdb3d。
  - lean-phase04 は b3bdb3d から派生したブランチ（commit は報告に記載）。
- **Phase 02:** 限定試験は完了した（判定は PARTIAL。詳しくは FEASIBILITY_REPORT_PHASE02_JA.md の §8）。
- **Phase 03:** ブランチ lean-phase03。判定は PARTIAL（FEASIBILITY_REPORT_PHASE03_JA.md の §6）。
  - 奇数 T では、任意の長さの経路と W ≥ W* から、領域の非負性と 11 制約 G ≥ 0 を証明し、U001 と 44 件につないだ（`EL.Path.region_and_G`、`U001_odd_path`、`batch_odd_path`）。
- **Phase 04:** ブランチ lean-phase04。判定は PARTIAL（FEASIBILITY_REPORT_PHASE04_JA.md の §3）。
  - 偶数 T の主形式・追加形式、統一 W*（`EL.Path.WstarT`）、両偶奇の領域と G（`region_and_G_all`）、U001 と 44 件への接続（`batch_all_parities_path`）、Lemma S89（`S89_all`、`S89_even_identity`）、X_t・Z_t・Π_t を証明した。
  - 抽象 Bellman 補題、H₀、DIAG の基底段を証明した。具体的な S64、S68、8 ピースの上界、実経路の (C1) は未着手（SUPPORT_FUNCTION_AUDIT.md）。
  - CascadeModel の loading を全酵素に修正し、命題を両偶奇で定義し直した（証明はない）。
- S88、S151、Theorem 25 の形式証明は、まだない。

## 固定したバージョン

Lean 4.36.0、Mathlib v4.36.0（commit fc4f59e577fe）。

## 再現の手順（Phase 02 時点）

```
lake exe cache get                                  # Mathlib のビルド済みキャッシュ（lake clean は使わない）
lake build EnzymeLoadingLean.S88Cache               # 共通展開の照合（約 1 分）
python3 converter/batch_to_lean.py <review> selection/SELECTION.tsv 1,4,5,20,20
for b in 1 2 3 4 5; do lake build EnzymeLoadingLean.Batch.Data$b && lake env lean gen/GenSf$b.lean; done
bash tests/run_batch.sh 1 2 3 4 5                   # 約 1.6 時間。重い処理は 1 つずつ実行する
lake build EnzymeLoadingLean.Batch.Coverage EnzymeLoadingLean.Batch.Family EnzymeLoadingLean.S88Cover
python3 converter/check_udata.py                    # U 部分データとキーの照合（Python）
bash tests/run_tests.sh                             # 負例 21 件、受理例 2 件
lake env lean audit/AxiomAudit2.lean
```

Phase 03 の再現（重い処理は 1 つずつ実行する）:

```
python3 converter/batch_to_lean.py <review> selection/SELECTION.tsv 1,4,5,20,20   # selection/HEAVY.txt の 6 件を除外。既存ファイルと完全に一致する
python3 converter/check_frozen.py <path>/enzyme-loading-code-v2.31.zip           # 凍結データとの照合（50/50）
bash tests/run_phase03.sh                                                         # Phase 03 時点の手順（28 件）
```

Phase 04 の再現（約 15 分。重い処理は 1 つずつ実行する）:

```
lake exe cache get
bash tests/run_phase04.sh     # ビルド、公理監査（AxiomAudit3 + AxiomAudit4）、テスト 36 件（fail-closed）
cat tests/phase04_progress.log
```

### テスト件数の区別

- 現在（Phase 04）: 36 件。内訳は decide-false 20、type-error 1、refuted 5（偽の主張の否定をカーネルで証明）、accepted 8、Python 照合 2。
- Phase 03: 28 件（上の 36 件から refuted 5 と accepted 3 を除いたもの）。
- Phase 02: 23 件（負例 21、受理 2）。最初の再現手順（Phase 02 時点）の「負例 21 件、受理例 2 件」は、この時点の件数。

## 主な宣言

- `EL.Cert.sound_strict`: 新しい検査器の健全性。
- `EL.S88.stmt_fast`、`EL.S88.fast_C1S`: 展開の使い回しと、元の命題との接続。
- `EL.S88.crude_family`: 族補題。
- `EL.S88.piece_cover`、`EL.S88.C1_covered`: 8 ピースによる完全被覆。
- `EL.S88.Batch.batch_C1`: 44 件の (C1)。
- Phase 03:
  - `EL.Path.*`: 経路の積と和、Theorem 25 の形式、W*、S113-WSTAR、region_and_G、S89_odd。
  - `EL.Support.*`: 支持関数。
  - `EL.Network.*`: 定義と、Prop として記録した命題。
- `coverage_*`、`selection_split`、`U001_is_phase01`、`family_C1`: 網羅性、選定の分割、Phase 01 との一致、族補題による閉鎖。
- Phase 04:
  - `EL.Path.betaMain`、`deltaMain`、`betaExtra`、`deltaExtra`、`WstarEven`、`WstarT`: 偶数 T の形式と統一 W*。
  - `EL.Path.region_and_G_all`、`U001_all_parities_path`、`batch_all_parities_path`、`S89_all`、`S89_even_identity`、`WBOUND_L3`。
  - `EL.Path.PiT`、`XT`、`ZT` とその性質、`cut_m`、`cut_lvl2`。
  - `EL.Support.bellman`、`S64_step_abstract`、`H0`、`DIAG_base`。
  - `EL.Network.CascadeModel`（全酵素）、`LoadingLE`、`S151Statement`、`S54Statement`、`Theorem25Statement`。

## 守っていること

- sorry、admit、独自の公理、native_decide を使わない。
- Python の PASS を Lean 側の仮定にしない。
- クラッシュやメモリ不足を、拒否として数えない。
- Mathlib を巻き込む lake clean はしない。
- 2 CPU、8 GB の環境で、重い Lean の処理は 1 つずつ実行する。

## 既知の課題

- U036〜U040、U049 は、メモリ不足で認証できていない。
- 偶数 T の解析的前提は、Phase 04 で形式化した（解決済み）。
- Lemma S64 の具体形、S68、DIAG の帰納段、8 ピースの上界、実経路の (C1) は、まだ形式化していない。
- トークン数は測定できていない。
