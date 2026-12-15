# 局所外積の意味論（Phase 08、優先度 B2）

対象ファイル: `EnzymeLoadingLean/LetterSem.lean`、`EnzymeLoadingLean/MonoComplete.lean`。

## 1. 証明したこと

- `wedgeRow_sem`、`fold_sem`: 記号の外積行（詰め込み多項式）を評価すると、実数の外積行 `rwedgeRow` の畳み込みになる。
- `contrib_sem`、`collect_sem`、`symLetter_sem`: 記号文字の各成分を評価すると、同じ算法を実数で行った文字 `rLetter` の成分になる（so < 20）。全成分が `PG S 8` を満たす。
- 反対称性に当たる 2 つの事実:
  - `law_repeat_zero`: 同じ基底の 2 列で 0。
  - `law_five_zero`: 5 列以上で 0。
- 符号は Phase 07 の `sgn_eq_wedgeSign`, `msgn_eq_wedgeSign`（全場合の一致）を継承する。

## 2. 証明していないこと

- Mathlib の `ExteriorAlgebra` との同型。
- 外積の成分が行列の小行列式（Laplace 展開）に等しいという一般命題。
  - 必要な性質のうち、交代性（2 列一致で 0）と次数（5 列で 0）は上のとおり証明した。
  - 縮約と多重線形性の一般形は、文字の算法に沿った形（`fold_sem`）でだけ示した。

## 3. 負の試験

- Phase 07 の X02（平行移動の符号）、W 系の符号試験を継承する。
- Phase 08 では、新しい符号の負の試験は追加していない（wedge 符号の誤りは Phase 07 の試験で検出済み）。

## 4. 判定

- LOCAL-MINOR-SEMANTICS: **PARTIAL**（評価写像・交代性・次数は PASS。小行列式・外積代数との同型は NOT-RUN）
