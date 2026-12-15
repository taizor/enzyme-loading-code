# S82 の分解の監査（Phase 08、優先度 D）

## 1. 状態

| 項目 | 内容 | 判定 |
|---|---|---|
| D1 | 単一変数の接頭辞（prefix）の類の網羅 | NOT-RUN |
| D2 | テール = U 部分 + K 行 + P 行の分解 | PARTIAL |
| D3 | U001 と 44 件の全テールへの接続 | PARTIAL |
| D4 | 分解と非負性を分けて報告する | 実施（本書） |

## 2. D2 で得たもの

- `tail_sem`: テールの 9 成分（x = 1..9）を、生成元テールの評価として表す。
- 成分 1..3 を U 部分、4..6 を K 行、7..9 を P 行と呼ぶ（`TailCov` の定義）。
- `U_eq_iff`: U 部分の等号は U 類の番号の等号と同値。
- `uses_k` と `uses_p`: K 行と P 行の鏡像は、1,178 個の K 類に入る。
- S82 の命題（接頭辞ベクトルとテールの積が、U・K・P の寄与の和に分かれること）そのものは、Lean で述べていない。
  - そのため、D2 は PARTIAL とする。

## 3. D3 で得たもの

- Phase 07 の `batch44_tail` と `U001_tail` は、U001 と 44 件が明示した対（上昇生成元 × 最終列）のテールの U 部分であることを示す。
- Phase 08 の `U_eq_iff` は、各対の U 部分が 1,716 類のどれに当たるかを決める。
- この 2 つを合成し、「44 件が類番号 u の U 類である」と述べる定理は書いていない。
- `U_PARTITION.tsv` での照合（文字列の一致）は Python による確認にとどまる。

## 4. 非負性

S88 の非負性は、どの族についても新しい証明を加えていない。

- U 部分の (C1) は、Phase 02〜06 の 44 件だけが PASS で、継承である。
- K/P 行の一般下界 E_K = k₁(W − m − 1) − |k₂|(m + 1) は NOT-RUN。

## 5. 判定

| 判定項目 | 判定 |
|---|---|
| PREFIX-CLASS-COMPLETENESS | NOT-RUN |
| S82-DECOMPOSITION | PARTIAL |
| U001-FULL-TAIL-CONNECTION | PARTIAL |
| BATCH44-FULL-TAIL-CONNECTION | PARTIAL |
| LEVEL3B-COVERAGE | PARTIAL（文字・頂点・テールの被覆は PASS。接頭辞の網羅が残る） |
