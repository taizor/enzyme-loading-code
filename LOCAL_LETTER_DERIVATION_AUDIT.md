# 局所文字の独立導出の監査（Phase 07、優先度 B）

原典は凍結 v2.31 の lib/letters.py（列テンプレート、楔、単項式、頂点代入）と research/TIER_LETTER_DATABASE.json（SHA-256 02911ba3e2ad9b48946b9ee551150cfd6dc67a13fe57a3beab779fb06845c0ca）。Python のコードは import していない。Lean で生成器を書き直し、保存文字と比較した。DB の値を直接返す処理はない。

## 1. 生成器（EnzymeLoadingLean/LetterGen.lean）

| 段階 | 内容 | 宣言 |
|---|---|---|
| B1 列テンプレート | 形式の行 Pt + Σ_r (y_r − κ_r)(z_r − zP)（最終段: Pt − Pp + Σ_r y_r (z_r − zP)）。複合体は自列（法則 U + L_r、行 = 形式の行 + z_r）と担体列（法則 L_r、行 z_r、因子 W）。uK, uP, uT は単位列 | `formRow`, `cols`, `route` |
| B2 局所単項式 | 種類ごとの重複組合せ（最大 4 列）、X と u は 1 回まで、2 乗の複合体は種類ごとに 1 つまで。個数 153 / 145 / 100（Python と一致） | `cwr`, `monomials`, `lens` |
| B3 楔と縮約 | 4 ビットのマスク上の楔。符号 (−1)^{#(上の座標)} は Transfer20 の `wedgeSign` と一致（全場合をカーネル検査）。中間・最終段では Up, Pp を縮約し、最終段は FINAL のみ残す | `wedgeLaw`, `wedgeRow`, `contrib`, `symLetter`, `sgn_eq_wedgeSign`, `msgn_eq_wedgeSign` |
| 頂点代入 | 現れる位置ブロックだけを角 {0, n} / {(0,0),(n,0),(0,n)} に置く（itertools.product と同じ順） | `usedGroups`, `substPoly`, `vertexLetters` |

多項式は詰めた単項式（指数を 16 進の桁に格納）で計算する（カーネルの記憶量を減らすため）。比較の直前に (n, W) の `Poly` に戻す（`unpack`）。n, W 以外の変数が残った項は x₂ に写し、照合で必ず不一致になるようにした。

## 2. 照合（B5）

- ヒント（EL.LGenData、converter/lettergen_hints.py が DB の provenance から作成、信頼しない）は、単項式ごと・角の選び方ごとの保存文字番号（0 は零文字）。
- 単項式ごとに 1 つのカーネル定理（LGChunks/F, M0, M1, L、計 398 定理）で、生成した頂点文字とヒントの保存文字を `letEq`（両方向の成分ごとの多項式恒等式）で比較した。1 つの宣言に多数の単項式をまとめると、カーネルの簡約キャッシュで 8 GB を超えた（exit 137。拒否とは数えない）。
- 結果:

| 段の種類 | 単項式 | 記号的に零 | 非零の (単項式, 角) | 零の角 | 保存文字 |
|---|---|---|---|---|---|
| first | 153 | 108 | 163 | 0 | 79 |
| mid | 145 | 97 | 1,568 | 0 | 728 |
| last | 100 | 61 | 739 | 0 | 271 |

- **順方向**（`forward_coverage`）: 生成された頂点文字はすべて零または保存文字に等しい。
- **逆方向**（`reverse_coverage`）: 保存文字はすべて、ある単項式と角から生成される。
- **記号的等式**（`letEq_sound`）: `letEq` が真なら、すべての n, W で行列が等しい。
- **重複:** 非零の組 163 / 1,568 / 739 が 79 / 728 / 271 文字に写る（同じ文字が複数の組から生成される）。保存文字どうしの重複がないことは Lean では検査していない（DB の正準形による Python 側の事実）。
- **正規化と符号:** 楔の符号、担体の因子 W、Up/Pp の縮約、FINAL 以外の除去は、損傷テスト X11（担体列を除く）、X12（符号を常に +1）、X13（因子 W を除く）で、照合が失敗することを確認した。損傷のない写し（P7）は通る。
- 一方向だけの照合では足りない（X06: 空の文字は一方向では任意の保存文字に一致する）。保存文字が 1 つ生成されないと逆方向が崩れる（X07）。

## 3. 意味の健全性（B4）

- 楔の符号は Transfer20 の外積の符号（`wedgeSign`、結合律・反対称性・縮約の補題つき）と全場合で一致する。
- 生成器の楔は、基底ベクトルの楔 `wedge_blade` と同じ符号規則で、各列を基底の線形結合として展開したものの和である（双線形な展開を定義どおり計算）。
- Mathlib の ExteriorAlgebra との同型、または小行列式（Laplace 展開）との一般的な一致は証明していない。原典の letter_laplace（小行列式版）との交差検査も Lean では行っていない。

## 4. 錐との統合（B6）

- `gen_inCone`: 生成された頂点文字は、n ≥ 1, W ≥ 2n − 1 で、その段の種類の生成元の錐に入る。Phase 06 の `letter_inCone` を使い、686 件の証明書は再検査していない。

## 5. 判定

| 判定項目 | 判定 |
|---|---|
| LOCAL-COLUMN-TEMPLATES | PASS |
| LOCAL-MONOMIAL-COMPLETENESS | PARTIAL（列挙は規則の直接の実装で、個数 153/145/100 と順序がヒント 398 件と一致。「規則を満たす多重集合はすべて現れる」という命題の形式証明は未作成） |
| LOCAL-EXTERIOR-SOUNDNESS | PARTIAL（符号の一致は全場合 PASS。ExteriorAlgebra／小行列式との同型は未証明） |
| LOCAL-LETTER-GENERATOR | PASS |
| TRANSFER-SIGN-ALIGNMENT | PASS |
| LETTER-DERIVATION-PILOT | PASS（試行は第 1 段全体と中間段の最後の 10 単項式。その後に全数を実施） |
| DB-FORWARD-COVERAGE | PASS |
| DB-REVERSE-COVERAGE | PASS |
| DB-SYMBOLIC-EQUALITY | PASS |
| HULL-TO-GENERATOR-CONNECTION | PARTIAL（頂点 → 錐は PASS。hull 内部の評価写像の接着は NOT-RUN） |
| LEMMA-S55-LOCAL | PASS（局所文字の導出・照合・錐） |
| LEMMA-S55-FULL | PARTIAL（POSITION_HULL_AUDIT.md §5 の接着補題が残る） |
