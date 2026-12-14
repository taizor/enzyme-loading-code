# 支持関数・Lemma S64/S68/DIAG と実経路 (C1) の監査（Phase 06 で更新）

## 1. 証明の鎖（Phase 05 で閉じた）

実経路 → W ≥ W* → 領域と G ≥ 0 → 8 ピースの被覆 → s_f − bnd ≥ 0 → **h_{L−2}(−s_U) ≤ bnd** → **s_f − h_{L−2}(−s_U) ≥ 0**

| 段 | 宣言 | Phase |
|---|---|---|
| 領域と G | `EL.Path.region_and_G_all` | 04 |
| 被覆と証明書 | `EL.S88.C1_covered`, `upart_C1`, `Batch.batch_C1` | 02–03 |
| 具体的 S64 | `EL.S64.S64_eq`（S64_PROOF_AUDIT.md） | 05 |
| PREM-SIDED | `EL.S64.prem_sided` | 05 |
| 軸の上界 | `EL.S64.axis_bound` | 05 |
| DIAG（任意の t） | `EL.S64.diag` | 05 |
| 8 ピースの上界 | `EL.S64.piece_bound`（`mixed_*` 4 件、同符号 4 件） | 05 |
| 実経路の (C1) | **`EL.S64.U001_actual_C1`、`EL.S64.batch44_actual_C1`**（一般形は `actual_C1`） | 05 |

`U001_actual_C1` の仮定は、サイズ ≥ 1、T = m + 4 ≥ 4、W ≥ W*（`WstarT`）の 3 つだけである。領域の非負性、G、被覆、支持関数の上界、S64、DIAG は、どれも仮定に残っていない。

## 2. 各内容

- **PREM-SIDED（`prem_sided`）**：h_t ≤ F_t（すべての t と方向）。
  - F_t は lib/c1.Region.bounds の片側上界。偶数 t では FsE、奇数 t では FsE∘(−u)。
  - 混合符号の大きい側は X·M + Z·m、小さい側は (X−1)·M + (Z+1)·m。
  - 同符号の大きい側は X·max、小さい側は (X−1)·max。
  - 不変量 Z ≥ 1、X − Z ≥ 1 は `XZ_inv` で示した。
  - 基底段は H₀ の 9 点 × 8 射線、帰納段は 2 偶奇 × 8 射線 × 2 項を、`ray_reduce` で全方向に戻した。
- **DIAG（`diag`）**：h_t(±(1,1)) ≤ Π_t − 1。
  - 基底は `DIAG_base`。
  - 帰納段は S64 を u = (1,1) と (−1,−1) に適用し、Π ≥ 2 と `PiT_succ` から示した。
- **混合符号（`mixed_rec`、`mixed_init`、`S68_sided`）**：
  - p' = max(n·p + (n+1)·x, (n+1)·q + n·z)、q' = max(n·q + (n+1)·z, (n+1)·p + n·x)。
  - 初期値は p₀ = (n₀+1)·x + n₀·z、q₀ = n₀·x + (n₀+1)·z。
  - x ≥ z ≥ 0 のとき、偶数 t で p_t = X_t·x + Z_t·z、奇数 t で q_t = X_t·x + Z_t·z（大きい側の等式）。差は x − z 以上。
  - 小さい側は上界（PREM-SIDED）であり、等式ではない。境界 x = z、z = 0、x = z = 0 も同じ定理に含まれる。
- **8 ピース（`piece_bound`）**：S88Forms.piece の bnd を実数の `pieceBnd` に写して示した（`piece_eval`）。
  - 混合符号：F_t ≤ bnd。
  - 同符号：h(d) ≤ (M−m)·h(±e_big) + m·h(±(1,1))（`hT_comb`：劣加法性と斉次性）に、軸の上界と DIAG を組み合わせた。
  - d = −s_U、符号フラグ、big、par2 = [L−2 が奇数]（`L2_parity`）、切断 L−2 = m+1（`cut_lvl2`）を使った。
- **鏡映（`Ht_mirror`）**：文字集合が鏡映で閉じていること（`mirror_ok`、カーネル検査）から、すべての H_t が対称になる。

## 3. 到達水準

| 水準 | 内容 | 状態 |
|---|---|---|
| 1 | 証明書の不等式 s_f − bnd ≥ 0 | 継承 PASS（44 件） |
| 2 | 転記した 37 文字による到達集合に対する (C1) | **PASS（U001 と 44 件、両偶奇、任意長）** |
| 3a | 元の局所 20 状態転送との対応 | **PASS（Phase 06）**：`EL.Deriv.Horig_eq`、`EL.S64.U001_level3a`、`batch44_level3a`（TRANSFER_COMPLETENESS_AUDIT.md） |
| 3b | 全文字と hull vertex の被覆 | 一部：生成錐による 1,078 文字の被覆は完了（`EL.Cone.letter_inCone`）。位置領域の hull は未着手 |
| 3c | 元の行列式展開との接続 | 未着手（DB の導出、クラス分解、一般カーネル還元） |
| 4 | Theorem S88 全体 | 未証明（他の 1,606 件、vertex 32 件、first-family 24 件、K/P 1,178 行、S55） |
| 5 | Theorem S151 全体 | 未証明 |

## 3'. sided 族補題（Phase 06）

- `uniform_sided`：h_t(d) ≤ X_t·M(d) + Z_t·m(d)（M、m は大きい方と小さい方の絶対値）。PREM-SIDED から導いた。
- `sided_family`：s_f ≥ X_{L−2}·M(s_U) + Z_{L−2}·m(s_U) を領域点で満たす U 部分は、証明書なしで実経路の (C1) を満たす。
- `sided_le_crude`：sided 族の条件は crude 族（X·(|s_1| + |s_2|)）より弱い。

## 4. 反証テスト（tests/refute5）

| テスト | 内容 |
|---|---|
| Y1 | 段ごとのサイズを無視した固定転送 |
| Y2 | 基底段で b ≥ M を仮定すること |
| Y3 | 達成項 c1 の欠落 |
| Y10 | carrier の欠落 |
| Y4 | 偶奇による大きい側と小さい側の取り違え |
| Y5 | Z と Z+1 の混同 |
| Y6 | DIAG の強化（t=1 で等号） |
| Y7 | 切断 L−3 と L−2 の混同 |
| Y8 | 上界と等式の混同 |
| Y9 | 方向の符号の誤り |

いずれも、偽の主張の否定をカーネルで証明したものである。Phase 04 の X3（DIAG 基底の強化）も維持している。
