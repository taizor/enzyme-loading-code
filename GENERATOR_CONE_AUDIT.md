# 生成錐（Lemma S55 の錐の部分）の監査（Phase 06）

すべてカーネルで検査済み、公理は標準 3 つのみ。原典は凍結 v2.31 の notes/GENERATOR_CONES.md、verifiers/verify_generator_cones.py、certificates/generator_cones.json（SHA-256 9a507aef890d2b6c8160f5d4a1e2c702e3c1fb22e84ce87261cdeb0d1ed387bd）。

## 1. 一般健全性定理（C2、ConeCert.lean）

| 内容 | 宣言 |
|---|---|
| 代入 n = a + 1、W = s + 2a + 1 を Lean 側で行う（多項式の合成と正規化） | `substP`, `substN`, `eval_substP`, `eval_domain` |
| 係数がすべて非負なら、a, s ≥ 0 で値は定数項以上 | `eval_ge_constSum` |
| 符号判定：den と num_i が同じ符号の係数をもち、den の定数項が非零。負側の証明書も扱う | `signOK`, `signOK_sound` |
| 分母は定義域全体（境界 n = 1、W = 2n − 1 を含む）で非零。数値検査ではなく、定数項と係数符号による | `signOK_sound` |
| 成分ごとの恒等式 den·V = Σ num_i·G_i を、両辺のキーすべてで検査する。キーにない成分は両辺とも 0 | `certOK`, `cert_entry` |
| V は G_i の非負結合（20 × 20 の実行列として） | `cert_inCone` |

## 2. 任意の長さへの移送（C3）

| 内容 | 宣言 |
|---|---|
| 非負結合は積で閉じる（多重線形性） | `inCone_mul`, `sum_mul_sum_smul` |
| 語：各文字が錐に入れば、積は生成元語の錐に入る（段ごとに生成元集合が違ってよい） | `word_inCone`, `word_inConeL` |
| 生成元語のすべてで非負な成分は、語全体でも非負 | `entry_nonneg_of_inCone` |
| 格納された文字の語（初段・中間段・最終段、段ごとのサイズ） | `stored_word_inCone`, `stored_word_entry_nonneg` |

## 3. U-CONE-LEMMA（C4）

F(s) = s_f − h(−s_U) について、次を示した。

- 正斉次性（`Fu_smul`）。
- 超加法性（`Fu_add`）。
- 非負結合と e_f の非負倍で F ≥ 0 が保たれる（`ucone`）。

これは支持関数についての主張で、§2（文字行列の錐包含による経路の非負性）とは別の定理である。適用先は U 部分のベクトル (s_f, s_U) で、行列ではない。反証 Z12 は、錐結合を凸結合と取り違えると支持関数の上界が成り立たないことを示す。

## 4. 適用領域（C5）

- `generator_domain`：W ≥ W* なら、経路の全段 t ≤ L で W ≥ 2n_t − 1。
  - t < L は β_t ≥ 2n_t（`beta_ge`）と β_t ≤ W + 1 から導く。
  - t = L は Lemma S89 から導く。
  - H1 は使っていない。S55 と H1 の循環はない。
- `path_domain_inCone`：実経路の各段で、格納文字はその型の生成元の錐に入る。
- 反証 Z13：定義域の外（n = 1、W = −1）では first-032 の係数が負になる。

## 5. 実証明書の認証状態（C6）

- **限定試験 8 件**（`pilot_ok`, `pilot_inCone`）：first-029（単一生成元、パラメータなし）、first-001（2 生成元）、mid-006、mid-278（支持数 4）、mid-088（パラメータ依存の分母）、mid-082（端点で 0 になる分子）、last-166（支持数 4）、last-047（負側の分母）。
- **全 686 件**：実測で低負荷と確認できたので、全数を検査した。
  - 内訳は first 46（22 秒）、last 194（39 秒）、mid 446。
  - mid は一括だとメモリ不足になったため、56 件ずつ 8 モジュールに分け、import の鎖で 1 プロセスずつ検査した（各 23〜35 秒）。
  - まとめの定理は `certs_ok`。被覆（各文字はちょうど生成元か証明書のどちらか、件数 79/728/271 = 33+46 / 282+446 / 77+194）は `coverage`, `counts`。
  - 結論は `letter_inCone`：**1,078 文字すべてが、定義域上でその型の 392 生成元（33/282/77）の非負結合になる**（GENERATOR-COVERAGE-1078-392）。
- 個別の状態は GENERATOR_CERTIFICATE_COVERAGE.tsv（1,078 行）に記録した。
- 反証：Z08（負の係数）、Z09（零分母）、Z10（恒等式の破損）、Z11（生成元の欠落）。

## 6. S55 の残存前提

| 項目 | 状態 |
|---|---|
| 1. 生成錐証明書の健全性 | 完了（`cert_inCone`） |
| 2. 個別の生成錐証明書の認証 | 完了（686/686） |
| 3. 全 1,078 文字の生成元による被覆 | 完了（`letter_inCone`） |
| 4. 位置領域の hull による被覆（POSITION_HULL_LEMMA） | 未着手 |
| 5. 元の行列式転送との接続（DB の導出、一般カーネル還元） | 未着手（水準 3c） |
| 6. Lemma S55 全体 | 未完（4 と 5 が残る） |

生成元の最小性は主張しない（原典でも浮動小数点の LP による根拠だけ）。

## Phase 07 の追加（2026-12-15）

- 生成器で作った頂点文字が生成元の錐に入る（`EL.LGen.gen_inCone`）。686 件の証明書は再検査せず、Phase 06 の `letter_inCone` を使った。
- 位置の hull の一般部分（H = Δ₁ − Δ₁、任意長の平行移動、A → B ⊆ C、多重アフィン頂点還元）と、実テンプレートのブロックアフィン性・最終段の平行移動不変性を証明した（POSITION_HULL_AUDIT.md）。
- Lemma S55 全体は PARTIAL: 記号文字の評価写像に関する接着補題（次数条件 ⇒ BlockAffine、代入の健全性）が残る。
