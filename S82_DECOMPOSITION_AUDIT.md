# S82 の分解の監査（Phase 09 で更新、優先度 A2・A3・A5）

対象: `PrefixKP.lean`、`S82.lean`、`U44.lean`（新規。sorry なし、標準 3 公理のみ）。

## 1. 単一変数 prefix の完全性（A2）

- `mid_all` と `first_all`（カーネル）により、全ての保存文字（中間 728、最初 79）を水準 1 の形で分類した。分類の内容は KP_LOWER_BOUND_AUDIT.md §1 にある。
  - 水準 1 → 1 の成分を持つ中間文字は、単一変数文字 28 個だけである。
- これらの文字の U ブロックに K/P からの流入はない。流入・流出は形 0〜3 で尽きている。
- 正規化因子 f は、最初の文字で 1 か 0 に決まり、以後変わらない（`nxt_U`）。
  - f = 0（u_K、u_P、または prefix の消滅）では、比の形 (1, y) を使わない。
- S64 の `word_ratio` は一般の語には適用していない。f = 1 の場合の U 比が `Horig` に入ることは、`prefix_inv` の中で直接示した。
- Phase 07 の反証（Z07、X08 など）は回帰試験として維持した。

## 2. 分解定理（A3）

- `classVal`: 1 つの語の S88 類の値である。語は、最初の文字、中間文字（段 1..L−2）、段 L−1 の上昇生成元 i、段 L の最終生成元 j からなる。値は、水準 1 にとどまり、cut L−2 の後で水準 2 に上がり、最終状態 19 で終わる状態経路の和である。
- `classVal_tail`: classVal = Σ_{x=1..9} π_x t_x である。π は prefix 行、t は生成元テール（`realTail`）。
- `S82_split`: classVal = U 項 + K 項 + P 項である。状態の対応は次のとおり。
  - 1..3 = (f, e₁, e₂)
  - 4..6 = (c, d₁, d₂) = (s_c, k₁, k₂) との内積
  - 7..9 = (p, q₁, q₂)
- `S82_U`: U 項は次のどちらかである。
  - f = 1 のとき、s_f + s₁y₁ + s₂y₂。y は箱の中にあり、`Horig` に入る。
  - f = 0 のとき、0。
- `tail_vals`: 対 (r, e) のテールは、その類の保存テールを (b, c, W) = (n_{L−1}, n_L, W) で評価したものである。
- 監査した対応:
  - 状態番号 1..9
  - U = 1..3、K = 4..6、P = 7..9
  - (s_c, k₁, k₂) の順序と、P の鏡映 (p, q₂, q₁)
  - 符号ゲージ（水準 1 と最終状態では D = 1、Phase 06 の S53）
  - 文字の積の順序（行ベクトル × 文字。`rowR` と同じ）
  - cut 位置（L−2）
  - 正規化因子 f

## 3. 44 件の統合（A5）

- `align44`（カーネル）: 44 件の各々について、生成元の対 (i, j) が 4,752 対の (r, e) であることを確認した。さらに、テールが非零であること、U 類が保存値と一致すること、44 個の U 類が互いに異なることも確認した。
- `entry_U_vals`: 各 44 件の U 部分（(a, b, c, W) の多項式）と、その U 類の U 部分（(b, c, W) の詰め込み多項式）は、全ての (b, c, W) で一致する。
  - 根拠は `uMatch_sound`、`tailAt_eval`、`tail_vals`、`u_more` である。
- `C1U_44`: W ≥ W* の全ての実経路で、44 個の U 類は `Horig` の全ての U 比に対して (C1) を満たす。
  - 根拠は `batch44_level3a`、`formsW_eval`（両偶奇）、`substP_eval`、`le_h` である。
- 44 件の証明書は再認証していない。

## 4. 判定

| 判定項目 | 判定 |
|---|---|
| PREFIX-CLASS-COMPLETENESS | PASS |
| S82-DECOMPOSITION | PASS（保存文字の語、20 状態転送の水準） |
| BATCH44-U-ALIGNMENT | PASS |
| BATCH44-U-CONTRIBUTION | PASS（U 項。K/P 項は KP_LOWER_BOUND_AUDIT.md による） |
| U001-FULL-TAIL-CONNECTION | PASS（U001 は 44 件の 1 つ） |
| BATCH44-FULL-TAIL-CONNECTION | PASS |
| LEVEL3B-COVERAGE | PARTIAL（保存文字の語は被覆した。一般の文字を生成元の非負結合に分解した後、類の値が多重線形であることは形式化していない） |
