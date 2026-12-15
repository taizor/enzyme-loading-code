# S88 テール被覆の監査（Phase 08、優先度 C）

対象ファイル:
- データ: `TailData.lean`, `TailData2.lean`, `TailPart.lean`
- 定義: `TailCov.lean`
- カーネル検査: `TailRows.lean`, `TailClasses.lean`, `TailMisc.lean`, `TailPart.lean`
- 意味論: `TailSem.lean`

すべて sorry なし、標準 3 公理のみです。

## 1. 方針

- Python で作った**ヒント**（対ごとの類番号、代表対、類ごとの正準テール、U／K／P の番号、指紋の整列順）は信用しません。Lean が次の 2 点を検査します。
  1. 各対のテールを Phase 07 の生成元テール（`relR`, `colE`）から再計算し、ヒントの正準テールと一致すること。
  2. 指紋の狭義単調列によって、類が互いに異なること。
- 指紋点は (b, c, W) = (7, 13, 101) です。
  - 指紋の単射性はヒントではなく定理です（`inj_of_sorted`）。
  - 指紋が等しくないことから多項式が異なることが従います（`fpP_sound`）。
- 単なる個数ではなく、写像そのものを検査しました。全 4,752 対について「対 → 類 → U／K／P」の写像を表にしました（`TAIL_PAIR_MAP.tsv`）。

## 2. 結果

| 項目 | Lean の宣言 | 値 | 判定 |
|---|---|---|---|
| 対の被覆 | `rows_0..17`（`rowOK` 全 144 上昇生成元 × 33 最終列）、`riseL_eq`, `lastL_eq`, `lens` | 4,752 | PASS |
| 非零の積 | `nonzero_count`, `tail_zero_iff` | 3,792 | PASS |
| 相異なるテール | `classes_0..29`, `sorted_cls`, `tail_eq_iff` | 2,907 | PASS |
| 非零 U 部分 | `uses_u`, `sorted_u`, `U_eq_iff` | 1,716（零の部分を含めて 1,717） | PASS |
| K 行 | `uses_k`, `sorted_k` | 1,178 | PASS（計算検査と単射性。U と同じ形の ↔ 定理は未作成） |
| P 行 = K 行の鏡像 | `uses_p`（P 行 (p, q₁, q₂) ↦ (p, q₂, q₁) が K 行の類に入る） | 1,178 | PASS（同上） |
| U の族分割 | `TailPart.cnt_*`, `partition` | 1,650 / 8 / 2 / 32 / 24 | PARTIAL（下記） |
| 第 1 族のテール | `TailPart.firstfam_tails` | 24 類（各 1 テール） | PARTIAL（下記） |

## 3. 族分割（C4）について

- 族ラベルは `converter/upart_modes.py` が凍結証明書から作ります。
  - 参照ファイル: `s88_cert.json.gz` の mode、`vertex_cert.json.gz`、`firstfam_cert.json.gz`。
  - 1,716 個の U 部分文字列は、`s88_cert` の 1,716 個の鍵と集合として完全に一致しました（Python で確認）。
- カーネルが検査したこと:
  - 全ての類にちょうど 1 つのラベルがあること。
  - 個数が base 1,650、split 8、base4 2、vertex 32、第 1 族 24 であること。
  - 第 1 族の 24 類と vertex の 32 類が、2,907 個の相異なるテールのうちそれぞれ 24 個、32 個に現れること。
- ラベルが証明書の領域として正しいこと（各族の (C1) や補償）は証明していません。
- 論文の「第 1 族 240 テール（216 直接 + 24 補償）」は、上昇・最終生成元の**種類**（C0 + C1、C0 + FC と鏡像）で数えた別の数え方です。
  - Python 側の記録（review/notes/FIRSTFAM.md）では、216 個は base の U 部分を持ち、24 個が補償型です。
  - Lean で検査したのは補償型の 24 個だけです。種類ラベルによる 240 個の写像は NOT-RUN です。

## 4. 「45 件のみ」の表現の訂正（C5）

Phase 07 の台帳の「45 件の U 部分」という表現を、次のように改めます。

- 証明書付きの相異なる U 部分は **44 件**です。
  - U001 はこの 44 件に含まれます（別枠ではありません）。
  - 粗い族（crude family）に属するのは、このうち 11 件です。
- 44 件はすべて base の類であり、1,716 類の中にあります（`U_PARTITION.tsv` の文字列と照合済み）。
- 証明書のない base の類は 1,650 − 44 = **1,606 件**です。

## 5. 低負荷化（C6）

| ファイル | 内容 | 時間 |
|---|---|---|
| TailData | ヒントのデータ | 60 秒 |
| TailRows | 8 生成元ごとに 18 定理 | 146 秒 |
| TailClasses | 100 類ごとに 30 定理 | 144 秒 |
| TailMisc | 整列、個数、使用 | 114 秒 |
| TailPart | 族分割 | 75 秒 |

- 最大常駐メモリは約 5.2 GB でした。
- 試行の途中で、連結リストへの添字アクセスと全体に対する `contains` がメモリ不足になりました。チャンク単位の参照 `gd` とヒント `pUse` に置き換えて解消しました。
  - メモリ不足は拒否として数えていません。

## 6. 判定

| 判定項目 | 判定 |
|---|---|
| TAIL-PAIR-COVERAGE-4752 | PASS |
| NONZERO-PRODUCTS-3792 | PASS |
| DISTINCT-TAILS-2907 | PASS |
| NONZERO-U-PARTS-1716 | PASS |
| KP-ROWS-1178 | PASS |
| U-FAMILY-PARTITION | PARTIAL |
| FIRST-FAMILY-TAIL-MAP | PARTIAL |
