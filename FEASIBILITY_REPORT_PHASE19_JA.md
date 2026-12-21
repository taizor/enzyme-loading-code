# Phase 19 報告（優先度8 Lean 形式化、2026-12-21）：S88 の証明から Phase 02 のバッチ 44 件を外す

## 1. 方針

Phase 18 の錐による簡約で、(hU) に要るのは基底 28 類の (C1) だけになった。そのうち 9 類は、Phase 02 のバッチ（44 件の認証済み U 部分、約 1.9 MB）から得ていた。今回は、この 9 類を確かめるのに本当に必要なものだけを残し、S88 の証明からバッチ全体を外した。

## 2. 何が本当に使われているか（論理的な依存）

- audit/LogicalDeps19.lean で、S88 の証明が実際に使う定数を推移的に集め、モジュールごとに数えた。
- 結果：バッチ（Batch.*、Level3a、U44）は、基底 9 類の `C1U_of_44` を通してだけ使われていた。
- それなのに、バッチは GLink、BothG、ActualC1、Tails、S88Asm の import から、S88 の証明全体に入っていた。

## 3. 基底 9 類の新しい出典

| 類 | Phase 18 | Phase 19 |
|---|---|---|
| 404、509、1473 | 44 件のバッチ | 乗数の証明書（`uclsM`、新しく探索） |
| 458、632 | 44 件のバッチ | 拡張した領域での乗数の証明書（`uclsM2`、新しく探索） |
| 870、1439、1580、1631 | 44 件のバッチ | バッチの 4 件（U041〜U044）だけ（UBase4Data） |

- 乗数の証明書は Phase 11 の探索プログラム（converter/ulowm_search.py）で求めた。合わせて約 2.4 KB。
- 残る 4 類は、乗数の証明書が見つからなかった（線形計画が実行不能）。この 4 類は U 部分の端の方向なので、錐で置き換えることもできない。
- 4 件のデータとカーネルの検査はバッチからそのまま写した（converter/s88_base/gen_base4.py）。

## 4. 一般化した接続定理

- `EL.U44.C1U_of_aligned`（UAlign.lean）：次の 2 つから、その U 類の (C1) が実際の経路で成り立つ。
  - U 部分が各片で (C1) を満たすこと；
  - その U 部分が、ある tail の U 部分に一致すること（`uMatch` と `ok44`）。
- Phase 09 の `C1U_44` は、44 件の添字ごとに述べていた。今回は、1 件の U 部分についての定理にした。

## 5. ファイルの組み替え（名前は変えていない）

| 移したもの | 移す前 | 移した先 |
|---|---|---|
| `batch_odd_path`、`batch_all_parities_path`、`batch44_actual_C1` | GLink、BothG、ActualC1 | Level3a |
| `tailHints`、`batch44_check`、`batch44_tail` | Tails | TailsBatch（新規） |
| `C1U_of_44`、`remaining_hU` | S88Asm | S88Asm44（新規） |
| 評価の補題（`tailAt_eval`、`args_eval` など）、`ok44` | U44 | UAlign（新規） |
| `sided_le_crude` | Level3a | ActualC1 |

- 既存のテストは、import の行を 2 つ（P1_region_G_all、P5_actual_C1）を Level3a に変えただけである。

## 6. 効果

| | Phase 18 | Phase 19 |
|---|---|---|
| S88Paper の依存ファイル | 146 個、5.08 MB | 128 個、3.22 MB |
| 外れたファイル | — | 23 個、1.98 MB（Batch.* 21 個、Level3a、U44） |
| 加えたファイル | — | 5 個、0.13 MB（UAlign、UBase4Data、UBase4、ULowM2、ULowDom2） |
| 基底 9 類の検査 | 44 件のバッチ全体 | 乗数の証明書 5 件 + バッチの 4 件 |

- 論理的な依存と import の依存がほぼ一致した：S88Paper が import する 128 個のうち 125 個（3.21 MB）を、S88 と S88_class の証明が実際に使う。使わないのは 3 個（S88UPart、S88UPartData、TailData2、合わせて約 10 KB）だけ。
- カーネル時間：UBase4Data（4 件）は 623 秒、1 件あたり約 156 秒。同じ割合なら、外した 40 件は約 1.7 時間分になる（推定）。UConeBase は 40 秒。

## 7. 検証

- テスト 186 件すべて PASS（Phase 18 の 181 件 + 5 件：P13、P14、N13、N14、R11）。
- 公理監査：標準 660、公理なし 21、不正 0。S88、S88_class、新しい定理は propext、Classical.choice、Quot.sound だけに依存する。
- 上流のファイルを変えたので、ライブラリ全体をビルドし直した（UConeChecks 3,888 秒、FFCheck 6 個で約 60 分など）。エラーは 0 件。

## 8. 残りの大きな部分

| 部分 | 大きさ | 内容 |
|---|---|---|
| TailData、TierDBData | 約 1.2 MB | 前提のデータ（縮めない） |
| FFCheck・FFData・FFSem | 約 0.42 MB | 第 1 族 24 類（次の候補） |
| UConeData | 約 0.13 MB | 錐のデータ |
| 鎖の証明書（Vx、4 類） | 約 0.2 MB | 乗数の証明書が見つからない 4 類 |
