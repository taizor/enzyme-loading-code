# CHECKPOINT — 優先度8 Lean 形式化 Phase 03（2026-12-14）

## 報告言語（必ず引き継ぐこと）

途中経過、作業説明、障害報告、数学的説明、検証結果、最終報告、引継ぎプロンプトは、**すべて日本語**で書く。コード、識別子、検証ログ、国際公開用の README は英語のままでよい。

## 状態

- **公開版:** v2.31 は凍結済み。main とタグ v2.31 は 3e68c6e、Zenodo は 10.5281/zenodo.24453096。どれも変更していない。
- **Lean の作業:**
  - lean-phase01 は d7d1245。
  - lean-phase02 は 63a3d0a。
  - lean-phase03 はそこから派生したブランチ（commit は報告に記載）。
- **Phase 02:** 限定試験は完了した（判定は PARTIAL。詳しくは FEASIBILITY_REPORT_PHASE02_JA.md の §8）。
- **Phase 03:** ブランチ lean-phase03。判定は PARTIAL（FEASIBILITY_REPORT_PHASE03_JA.md の §6）。
  - 奇数 T では、任意の長さの経路と W ≥ W* から、領域の非負性と 11 制約 G ≥ 0 を証明し、U001 と 44 件につないだ（`EL.Path.region_and_G`、`U001_odd_path`、`batch_odd_path`）。
- S88、S151、Theorem 25 の形式証明は、まだない。

## 固定したバージョン

Lean 4.36.0、Mathlib v4.36.0（commit fc4f59e577fe）。

## 再現の手順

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
bash tests/run_phase03.sh                                                         # ビルド、公理監査、テスト（fail-closed。28 件）
```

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

## 守っていること

- sorry、admit、独自の公理、native_decide を使わない。
- Python の PASS を Lean 側の仮定にしない。
- クラッシュやメモリ不足を、拒否として数えない。
- Mathlib を巻き込む lake clean はしない。
- 2 CPU、8 GB の環境で、重い Lean の処理は 1 つずつ実行する。

## 既知の課題

- U036〜U040、U049 は、メモリ不足で認証できていない。
- 偶数 T（todd = false）の解析的前提は、まだ形式化していない。
- Lemma S64、S68、DIAG は、まだ形式化していない。
- トークン数は測定できていない。
