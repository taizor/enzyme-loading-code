# CHECKPOINT — 優先度8 Lean 形式化 Phase 01（2026-12-14）

## 状態

- **公開版:** v2.31 は凍結済みです。Zenodo 10.5281/zenodo.24453096、GitHub タグ v2.31 = 3e68c6e で、作業ツリーに差分はありません。
- **Lean の作業場所:** /home/claude/lean-phase01（ブランチ `lean-phase01`）。v2.31 の main には触れていません。
- **Phase 01:** 限定試験として完了しました（判定は FEASIBILITY_REPORT_JA.md の §8）。Theorem S151 と Theorem 25 の形式証明は、まだありません。

## 固定したバージョン

- Lean 4.36.0（`lean-toolchain`）
- Mathlib v4.36.0（commit fc4f59e577fe、`lake-manifest.json`）

## 再現の手順

```
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
lake exe cache get          # Mathlib のビルド済みキャッシュ
lake build                  # 約 12 分（2 CPU）。最大メモリ約 5.1 GB
lake env lean audit/AxiomAudit.lean
bash tests/run_tests.sh     # 負例 9 件と受理 2 件。v2.31 の review/ が必要（環境変数 REVIEW）
```

## ファイルの役割

**Lean**

- `EnzymeLoadingLean/PolyCert.lean`: 汎用の検証器と健全性定理（`EL.Cert.sound`）。手書き。
- `EnzymeLoadingLean/S88Forms.lean`: 命題側。uparts.py の forms・pieces・lvl2 を手で書き写したもの。
- `EnzymeLoadingLean/S88UPartData.lean`: U 部分のキーと乗数。converter が生成。
- `EnzymeLoadingLean/S88UPart.lean`: 16 ピースのカーネル認証と `upart_C1`。
- `EnzymeLoadingLean/S88PyPolys.lean` と `S88Align.lean`: v2.31 検証器ライブラリとの照合。

**その他**

- `converter/s88_upart_to_lean.py`: 変換スクリプト。信頼する対象ではなく、Lean が計算し直します。
- `tests/`: 負例、受理例、一致検査。結果は `tests/results/TEST_RESULTS.tsv`。
- `audit/`: 公理の監査。
- `tools/memtime.py`: 実行時間と最大メモリの測定。

## 守っていること

- sorry、admit、独自の公理、native_decide を使わない。
- Python の PASS を Lean 側の仮定にしない。
- 検証器の健全性、個別証明書の認証、対象補題の形式証明、S151 全体の形式証明を、はっきり区別する。
- 判定にクラッシュや時間切れを含めない。

## 次の作業

FEASIBILITY_REPORT_JA.md の §9 を参照してください。最初は Phase 02（カーネル性能の改善）です。
