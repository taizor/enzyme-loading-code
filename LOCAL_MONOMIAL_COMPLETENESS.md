# 局所単項式の網羅性（Phase 08、優先度 B1）

対象ファイル: `EnzymeLoadingLean/MonoComplete.lean`（新規。sorry なし、標準 3 公理のみ）。

## 1. 主張

`monomials_complete`: 段 t < 3 で、
- 種類の列 ms の長さが 4 以下、
- 各種類が `kindsOf t` に属する、
- `validMs ms = true`（列の規則）、
- 複合列の 2 重化フラグ dbl は、その種類が 2 回以上現れるときだけ立つ、

のとき、規則から作った単項式 `mkVl t ms dbl` は Lean の列挙 `monomials t` に含まれる。

- 規則（論文の局所列の作り方）と実装（`monomials` の列挙）が一致する向きを、長さで場合分けせずに証明した。
- 重複組合せの列挙 `cwr` が全ての長さ ≤ 4 の多重集合を覆うことは、段ごとに `decide` で確認した（`cwr_covers_0/1/2`）。この部分だけは有限検査である。
- 逆向き（列挙の各元が規則を満たす）は、Phase 07 の `mon_facts` と `mon_shape` が与える。

## 2. 0 になる場合

- `law_repeat_zero`: 同じ基底法則が 2 列に現れれば、間にどの列があっても外積は 0（反対称性）。
  - 規則が「同じ種類を同じ基底で 2 回使う列」を除外してよい根拠になる。
- `law_five_zero`: 4 次元の法則空間では、5 列以上の外積は 0（次数の議論 `fold_grade`）。
  - 長さ ≤ 4 に制限してよい根拠になる。

## 3. 負の試験

- Y05_missing_monomial: 同じ種類 X の 2 重使用は validMs で拒否され、X² は局所単項式でない。反証が受理された（PASS）。

## 4. 判定

- LOCAL-MONOMIAL-COMPLETENESS: **PASS**（Phase 07 の PARTIAL から昇格）
- S55-MONOMIAL-COMPLETE: **PASS**
